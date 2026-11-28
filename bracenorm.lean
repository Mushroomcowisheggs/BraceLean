import Lean

/-!
# bracenorm —— 一键规范化器：标准 Lean → 花括号方言

用法：
    lean --run bracenorm.lean <输入.lean> [输出.lean]

算法：整文件解析成语法树后做**插入式文本改写**（只在记号边界插入 `{ }`/`;`、
替换极少数关键字记号），原文文本与注释全部原样保留。由于不移动任何记号的
列位置，且显式分隔符只会放松解析约束，改写后文件的解析结果与原文件一致。

转换表（输出为无关键字后缀的花括号方言，与原生写法自动共存）：
* 顶层命令序列           → `{ c1; c2; ... }`
* `namespace N ... end`  → `namespace N { ... }`（`section` 同理）
* `mutual ... end`       → `mutual { ... }`
* `do` 布局块            → 原生 `do { ...; ... }`（withoutPosition，免布局）
* `by` 策略块            → `by { ...; ... }`（原生 `by { }` 有列检查）
* `match`/`fun` 分支     → `match ... with { ... }` / `fun { ... }`
* `where` 结构实例       → `:= { x := v; ... }`（分号字面量）
* `structure` 字段       → `structure S where { x : T; ...; }`
无法安全转换的（方程定义、letRec、computedField 等）只发警告、保持原样。
-/

open Lean

structure Edit where
  pos  : String.Pos.Raw
  stop : String.Pos.Raw
  text : String
  deriving Inhabited

abbrev R := Array Edit × Array String

def ins (p : String.Pos.Raw) (t : String) : Edit := ⟨p, p, t⟩
def rep (p q : String.Pos.Raw) (t : String) : Edit := ⟨p, q, t⟩
def emit (e : Edit) : R := (#[e], #[])
def emitAll (es : Array Edit) : R := (es, #[])
def warn (w : String) : R := (#[], #[w])
def pureR : R := (#[], #[])

instance : Append R where
  append a b := (a.1 ++ b.1, a.2 ++ b.2)

def concatR (rs : Array R) : R := rs.foldl (init := pureR) (· ++ ·)

def posStr (src : String) (p : String.Pos.Raw) : String :=
  let parts := ((src.toRawSubstring.extract 0 p).toString).splitOn "\n"
  s!"{parts.length}:{(parts.getLastD "").length + 1}"

-- ── 语法小工具 ──────────────────────────────────────────────

def kindStr (s : Syntax) : String := s.getKind.toString
def isNullKind (s : Syntax) : Bool := s.isOfKind `null
def emptySlot (s : Syntax) : Bool := isNullKind s && s.getArgs.isEmpty
def atomVal (s : Syntax) : String := match s with | .atom _ v => v | _ => ""

def itemChildren (args : Array Syntax) : Array Syntax :=
  args.filter fun a => !isNullKind a && !a.isAtom

/-- 间隙文本里是否已有 `;`（间隙只可能含空白与注释） -/
def gapHasSemi (src : String) (lo hi : String.Pos.Raw) : Bool :=
  let cs := ((src.toRawSubstring.extract lo hi).toString).toList
  let rec go (cs : List Char) (inLine inBlock : Bool) : Bool :=
    match cs with
    | [] => false
    | '-' :: '-' :: rest => if inBlock then go rest inLine inBlock else go rest true inBlock
    | '/' :: '-' :: rest => if inLine || inBlock then go rest inLine inBlock else go rest inLine true
    | '-' :: '/' :: rest => if inBlock then go rest inLine false else go rest inLine inBlock
    | '\n' :: rest => if inBlock then go rest inLine inBlock else go rest false inBlock
    | ';' :: rest => if inLine || inBlock then go rest inLine inBlock else true
    | _ :: rest => go rest inLine inBlock
  go cs false false

/-- doSeqItem 尾部自带 `;` 槽 -/
def doTrailingSep (it : Syntax) : Bool :=
  it.getArgs.size ≥ 2 && !emptySlot it.getArgs[1]!

def noTrailingSep : Syntax → Bool := fun _ => false

def sepEdits (src : String) (trailingSep? : Syntax → Bool) (items : Array Syntax) : R := Id.run do
  let mut r : R := pureR
  for h in [1:items.size] do
    let prev := items[h-1]!
    let cur := items[h]!
    let lo := prev.getTailPos?.getD 0
    let hi := cur.getPos?.getD 0
    unless trailingSep? prev || gapHasSemi src lo hi do
      r := r ++ emit (ins hi "; ")
  r

/-- 包花括号：关键字尾插 `{`，序列尾插 `}` -/
def wrapEdits (kwTail? : Option String.Pos.Raw) (seq : Syntax) : Array Edit :=
  let openAt := kwTail?.getD (seq.getPos?.getD 0)
  let closeAt := seq.getTailPos?.getD 0
  #[ins openAt " {", ins closeAt " }"]

-- ── 分构造改写 ──────────────────────────────────────────────

/-- matchAlts：`|` → `;` 分隔（首个 `|` 删除）；模式含或模式等复杂形则放弃 -/
def altEdits (alts : Syntax) : Option (Array Edit) := Id.run do
  let items := alts[0].getArgs
  let simple := items.all fun alt =>
    alt.getArgs.size == 4 && alt[1]!.getArgs.size == 1 && alt[1]![0]!.getArgs.size == 1
  if !simple then
    return none
  let mut es := #[]
  for h in [0:items.size] do
    let bar := (items[h]!).getArgs[0]!
    if atomVal bar == "|" then
      match bar.getPos?, bar.getTailPos? with
      | some p, some q =>
        es := es.push <| if h == 0 then rep p q "" else rep p q "; "
      | _, _ => pure ()
    else
      return none
  some es

/-- do 布局块 / 已带花括号的 do 块 -/
def doWraps (src : String) (stx : Syntax) : R := Id.run do
  let args := stx.getArgs
  let mut r : R := pureR
  for k in [0:args.size] do
    let c := args[k]!
    let ck := kindStr c
    if ck == "Lean.Parser.Term.doSeqIndent" then
      let mut kwTail? : Option String.Pos.Raw := none
      for i in [0:k] do
        if (args[i]!).isAtom then kwTail? := (args[i]!).getTailPos?
      let items := itemChildren c[0].getArgs
      r := r ++ concatR #[emitAll (wrapEdits kwTail? c), sepEdits src doTrailingSep items]
    else if ck == "Lean.Parser.Term.doSeqBracketed" then
      let items := itemChildren c[1].getArgs
      r := r ++ sepEdits src doTrailingSep items
  r

/-- match e with | ... → match e with { ...; ... } -/
def matchRewrite (src : String) (m : Syntax) : R :=
  if !(emptySlot m[1]! && emptySlot m[2]!) then
    warn (s!"{posStr src (m.getPos?.getD 0)}: match 变体未转换")
  else if m[3]!.getArgs.any fun d => !emptySlot d[0]! then
    warn (s!"{posStr src (m.getPos?.getD 0)}: `match h : e` 带名判别式未转换")
  else
    match altEdits m[5]! with
    | none => warn (s!"{posStr src (m.getPos?.getD 0)}: match 分支含复杂模式，未转换")
    | some aes =>
      concatR #[emit (ins (m[4]!.getTailPos?.getD 0) " {"),
                emitAll aes,
                emit (ins (m[5]!.getTailPos?.getD 0) " }")]

/-- fun | ... → fun { ...; ... } -/
def funRewrite (src : String) (f : Syntax) : R :=
  match altEdits f[1]! with
  | none => warn (s!"{posStr src (f.getPos?.getD 0)}: fun 分支含复杂模式，未转换")
  | some aes =>
    let atPos := f[0]!.getTailPos?.getD 0
    concatR #[emit (ins atPos " {"),
              emitAll aes,
              emit (ins (f[1]!.getTailPos?.getD 0) " }")]

/-- where 字段形如 `x := v`（无简写/点路径/with） -/
def fieldOK (f : Syntax) : Bool :=
  kindStr f == "Lean.Parser.Term.structInstField" &&
  f.getArgs.size == 2 && f[0]!.getArgs.size == 2 && f[0]![0]!.isIdent &&
  emptySlot (f[0]![1]!) && f[1]!.getArgs.size == 3 &&
  emptySlot (f[1]![0]!) && emptySlot (f[1]![1]!) &&
  kindStr (f[1]![2]!) == "Lean.Parser.Term.structInstFieldDef"

/-- where x := v; y := w → := { x := v; y := w } -/
def whereRewrite (src : String) (w : Syntax) : R :=
  if !(emptySlot w[2]!) then
    warn (s!"{posStr src (w.getPos?.getD 0)}: where ... finally 子句未转换")
  else
    let fields := w[1]![0]!.getArgs.filter (fun f => !isNullKind f || !emptySlot f)
    if !(fields.all fieldOK) then
      warn (s!"{posStr src (w.getPos?.getD 0)}: where 字段含简写/点路径/with 等，未转换")
    else
      concatR #[emit (rep (w[0]!.getPos?.getD 0) (w[0]!.getTailPos?.getD 0) ":= {"),
                sepEdits src noTrailingSep (itemChildren w[1]![0]!.getArgs),
                emit (ins (w[1]!.getTailPos?.getD 0) " }")]

/-- structure 字段形如 `x : T`（无默认值/修饰符） -/
def structFieldOK (f : Syntax) : Bool :=
  kindStr f == "Lean.Parser.Command.structSimpleBinder" &&
  f.getArgs.size == 4 && (f[0]!.getArgs.all emptySlot) && f[1]!.isIdent &&
  f[2]!.getArgs.size == 2 && emptySlot (f[2]![0]!) &&
  f[2]![1]!.getArgs.size == 1 &&
  kindStr (f[2]![1]![0]!) == "Lean.Parser.Term.typeSpec" &&
  emptySlot (f[3]!)

/-- structure S where x : T / y : U → structure S where { x : T; y : U; } -/
def structCmdRewrite (src : String) (s : Syntax) : R :=
  let p := s.getPos?.getD 0
  if !(emptySlot s[3]!) then
    warn (s!"{posStr src p}: structure ... extends ... 未转换")
  else if !(s[5]![0]!.getArgs.isEmpty) then
    warn (s!"{posStr src p}: structure ... deriving ... 未转换")
  else if s[4]!.getArgs.size != 3 then
    warn (s!"{posStr src p}: structure 形状未知，未转换")
  else
    let fc := s[4]!
    let fields := fc[2]![0]!.getArgs.filter (fun f => !isNullKind f || !emptySlot f)
    if !(fields.all structFieldOK) then
      warn (s!"{posStr src p}: structure 字段含默认值/修饰符等，未转换")
    else
      concatR #[emit (ins (fc[0]!.getTailPos?.getD 0) " {"),
                sepEdits src noTrailingSep fields,
                emit (ins (fc[2]!.getTailPos?.getD 0) " ; }")]

/-- by { t1; t2 } → by { t1; t2 }（方言分号形式，免列检查） -/
def byRewrite (src : String) (b : Syntax) : R :=
  let seq := b[1]!
  if seq.getArgs.size != 1 then
    warn (s!"{posStr src (b.getPos?.getD 0)}: by 块形状未知，未转换")
  else
    let inner := seq[0]!
    let ik := kindStr inner
    let atPos := b[0]!.getTailPos?.getD 0
    if ik == "Lean.Parser.Tactic.tacticSeq1Indented" then
      concatR #[emitAll (wrapEdits (some atPos) inner),
                sepEdits src noTrailingSep (itemChildren inner[0].getArgs)]
    else if ik == "Lean.Parser.Tactic.tacticSeqBracketed" then
      concatR #[sepEdits src noTrailingSep (itemChildren inner[1].getArgs)]
    else
      warn (s!"{posStr src (b.getPos?.getD 0)}: by 策略序列形状未知，未转换")

/-- mutual ... end → mutual { ... } -/
def mutualRewrite (src : String) (m : Syntax) : R :=
  if m.getArgs.size != 3 then
    warn (s!"{posStr src (m.getPos?.getD 0)}: mutual 形状未知，未转换")
  else
    let atPos := m[0]!.getTailPos?.getD 0
    concatR #[emit (ins atPos " {"),
              sepEdits src noTrailingSep m[1]!.getArgs,
              emit (rep (m[2]!.getPos?.getD 0) (m[2]!.getTailPos?.getD 0) " }")]

/-- 方程定义 `def f : T | p => e | ...` → `def f : T := fun { p => e; ... }` -/
def eqnDefRewrite (src : String) (d : Syntax) : R :=
  let p := d.getPos?.getD 0
  if !(emptySlot d[2]!) then
    warn (s!"{posStr src p}: 方程定义带 where 子句，保持原样（布局敏感）")
  else if !(d[1]![0]!.getArgs.isEmpty && d[1]![1]!.getArgs.isEmpty) then
    warn (s!"{posStr src p}: 方程定义带 termination/deriving 后缀，保持原样（布局敏感）")
  else
    match altEdits d[0]! with
    | none => warn (s!"{posStr src p}: 方程定义含复杂模式，保持原样（布局敏感）")
    | some aes =>
      concatR #[emit (ins (d[0]!.getPos?.getD 0) ":= fun { "),
                emitAll aes,
                emit (ins (d[0]!.getTailPos?.getD 0) " }")]

/-- 语法树遍历：已知构造改写 + do 块包装 + 递归 + 未知布局构造告警 -/
partial def walk (src : String) (stx : Syntax) (inLetChain : Bool := false) : R :=
  match stx with
  | .node _ _ args =>
    let k := kindStr stx
    if k == "Lean.Parser.Term.let" || k == "Lean.Parser.Term.have" then
      -- `let x := e \n body` → `{ let x := e; body }`（顶层绑定链包一层花括号，链内用分号分隔）
      let lastIdx := args.size - 1
      let last := args[lastIdx]!
      let wrapR : R :=
        if !inLetChain then
          emitAll #[ins (stx.getPos?.getD 0) "{ ", ins (stx.getTailPos?.getD 0) " }"]
        else pureR
      let sepR : R :=
        if args.size ≥ 2 && !(gapHasSemi src (args[args.size - 2]!.getTailPos?.getD 0) (last.getPos?.getD 0)) then
          emit (ins (last.getPos?.getD 0) "; ")
        else pureR
      let rec_ := concatR (args.mapIdx fun i a => walk src a (inLetChain := i == lastIdx))
      wrapR ++ sepR ++ doWraps src stx ++ rec_
    else
      let specific : R :=
        if k == "Lean.Parser.Term.match" then matchRewrite src stx
        else if k == "Lean.Parser.Term.fun" && args.size ≥ 2 &&
                kindStr args[1]! == "Lean.Parser.Term.matchAlts" then funRewrite src stx
        else if k == "Lean.Parser.Command.whereStructInst" then whereRewrite src stx
        else if k == "Lean.Parser.Command.structure" then structCmdRewrite src stx
        else if k == "Lean.Parser.Term.byTactic" then byRewrite src stx
        else if k == "Lean.Parser.Command.mutual" then mutualRewrite src stx
        else if k == "Lean.Parser.Term.matchAltsWhereDecls" then eqnDefRewrite src stx
        else if k.contains "letRec" then
          warn (s!"{posStr src (stx.getPos?.getD 0)}: letRec/where 子句保持原样（布局敏感）")
        else if k.contains "computedField" then
          warn (s!"{posStr src (stx.getPos?.getD 0)}: computedField 保持原样（布局敏感）")
        else pureR
      let rec_ := concatR (args.map fun a => walk src a false)
      specific ++ doWraps src stx ++ rec_
  | _ => pureR

-- ── 命令列表：namespace/section 分组 + 分号 ──────────────────

partial def findEnd (cmds : Array Syntax) (start stop : Nat) : Nat := Id.run do
  let mut d := 1
  let mut i := start
  while i < stop do
    let k := kindStr cmds[i]!
    if k == "Lean.Parser.Command.namespace" || k == "Lean.Parser.Command.section" then
      d := d + 1
    else if k == "Lean.Parser.Command.end" then
      d := d - 1
      if d == 0 then return i
    i := i + 1
  stop

partial def processScope (src : String) (cmds : Array Syntax) (start stop : Nat) : R := Id.run do
  let mut r : R := pureR
  let mut i := start
  let mut first := true
  while i < stop do
    let c := cmds[i]!
    let k := kindStr c
    let headPos := c.getPos?.getD 0
    if k == "Lean.Parser.Command.namespace" || k == "Lean.Parser.Command.section" then
      let j := findEnd cmds (i+1) stop
      if !first then r := r ++ emit (ins headPos "; ")
      first := false
      if k == "Lean.Parser.Command.namespace" then
        r := r ++ emit (ins (c[1]!.getTailPos?.getD 0) " {")
      else
        if emptySlot c[2]! then
          r := r ++ emit (ins (c[1]!.getTailPos?.getD 0) " {")
        else
          r := r ++ emit (ins (c[2]!.getTailPos?.getD 0) " {")
      r := r ++ processScope src cmds (i+1) j
      if j < stop then
        r := r ++ emit (rep (cmds[j]!.getPos?.getD 0) (cmds[j]!.getTailPos?.getD 0) " }")
      i := j + 1
    else
      if !first then r := r ++ emit (ins headPos "; ")
      first := false
      i := i + 1
  r

-- ── 编辑应用 ────────────────────────────────────────────────

def applyEdits (src : String) (edits : Array Edit) : Except String String := do
  let withIdx := edits.mapIdx fun i e => (e, i)
  let sorted := withIdx.qsort fun a b =>
    if a.1.pos == b.1.pos then a.2 < b.2 else a.1.pos < b.1.pos
  let mut out : Array String := #[]
  let mut cursor : String.Pos.Raw := 0
  for (e, _) in sorted do
    if e.pos < cursor then
      throw s!"编辑重叠于字节 {e.pos}"
    out := out.push ((src.toRawSubstring.extract cursor e.pos).toString)
    out := out.push e.text
    cursor := max e.stop e.pos
  out := out.push ((src.toRawSubstring.extract cursor src.toRawSubstring.stopPos).toString)
  return String.join out.toList

-- ── 方言外壳（与 Brace.lean 同步；输出文件自包含） ────────

def dialectDecls : String :=
  "open Lean Elab Command

elab \"module \" \"{\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" \";\" : command => do
  for c in (cmds : Array (Syntax)) do
    elabCommand c

elab \"{\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  for c in (cmds : Array (Syntax)) do
    elabCommand c

elab \"namespace \" ns:ident \" {\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  elabCommand (← `(command| namespace $ns))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end $ns))

elab \"section \" ns:ident \" {\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  elabCommand (← `(command| section $ns))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end $ns))

elab \"section \" \"{\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  elabCommand (← `(command| section))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end))

elab \"mutual \" \"{\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  elabCommand (← `(command| mutual $[$cmds:command]* end))

syntax (priority := 500) \"structure \" ident \" where \" \"{\" sepBy(ident \" : \" term, \";\", \"; \", allowTrailingSep) \"}\" : command
macro_rules
  | `(structure $id:ident where { $[$ns:ident : $ts:term];* }) =>
    `(command| structure $id:ident where $[($ns:ident : $ts:term)]*)

syntax (name := braceBy) (priority := 2000) \"by \" \"{\" sepBy(tactic, \";\", \"; \", allowTrailingSep) \"}\" : term
macro_rules (kind := braceBy)
  | `(by { $[$ts:tactic];* }) => `(by $[$ts:tactic];*)

syntax (name := semiStructLit) (priority := 2000) \"{\" sepBy(ident \" := \" term, \";\", \"; \", allowTrailingSep) \"}\" : term
macro_rules (kind := semiStructLit)
  | `({ $[$ns:ident := $vs:term];* }) => `({ $[$ns:ident := $vs:term],* })

syntax \"match \" term \" with \" \"{\" sepBy(term \" => \" term, \";\", \"; \", allowTrailingSep) \"}\" : term
macro_rules
  | `(match $e with { $[$ps => $es];* }) => `(match ($e) with $[| $ps => $es]*)

syntax \"fun \" \"{\" sepBy(term \" => \" term, \";\", \"; \", allowTrailingSep) \"}\" : term
macro_rules
  | `(fun { $[$ps => $es];* }) => `(fun $[| $ps => $es]*)

syntax (name := braceLetBlock) (priority := 2000) \"{\" \"let \" letDecl \"; \" term \";\"? \"}\" : term
macro_rules (kind := braceLetBlock)
  | `({ let $d:letDecl ; $body:term $[;]? }) => `(let $d:letDecl ; $body)

syntax (name := braceHaveBlock) (priority := 2000) \"{\" \"have \" letDecl \"; \" term \";\"? \"}\" : term
macro_rules (kind := braceHaveBlock)
  | `({ have $d:letDecl ; $body:term $[;]? }) => `(have $d:letDecl ; $body)"

-- ── 主流程 ──────────────────────────────────────────────────

unsafe def run (inp outp : String) : IO Unit := do
  -- `Lean.Parser.mkInputContext` 默认启用 `normalizeLineEndings`（将 `\r\n` 转为 `\n`），
  -- 语法树中的字节偏移基于 LF 文本；因此这里必须先做 `crlfToLf`，
  -- 避免在 Windows CRLF 文件上出现偏移错位与 UTF-8 截断乱码。
  let src := (← IO.FS.readFile ⟨inp⟩).crlfToLf
  let (imports, _, _) ← Lean.Elab.parseImports src inp
  Lean.enableInitializersExecution
  Lean.initSearchPath (← Lean.findSysroot)
  let base : Array Import := #[{module := `Init}, {module := `Lean}]
  let imps := base ++ imports.filter fun i => !base.any (·.module == i.module)
  let env ← Lean.importModules (loadExts := true) imps {} 0
  let stx ← Lean.Parser.testParseModule env inp src
  let cmds := stx[1]!.getArgs.filter fun c => kindStr c != "Lean.Parser.Command.eoi"
  if cmds.isEmpty then
    throw (IO.userError "文件中没有命令")
  let (e1, w1) := walk src stx
  let (e2, w2) := processScope src cmds 0 cmds.size
  let firstPos := cmds[0]!.getPos?.getD 0
  let lastPos := cmds[cmds.size - 1]!.getTailPos?.getD 0
  let importHeader :=
    if imports.any (·.module == `Lean) then #[]
    else #[ins 0 "import Lean\n\n"]
  let openExtras := importHeader ++ #[
    ins firstPos ("-- ==== 花括号方言外壳（bracenorm 自动生成） ====\n" ++ dialectDecls ++ "\n\n-- ==== 规范化后的代码 ====\nmodule { ")
  ]
  let closeExtras := #[ins lastPos " };"]
  for w in w1 ++ w2 do
    IO.println s!"[警告] {w}"
  match applyEdits src (openExtras ++ e1 ++ e2 ++ closeExtras) with
  | .error e => throw (IO.userError e)
  | .ok out =>
    IO.FS.writeFile ⟨outp⟩ out
    IO.println s!"已写出：{outp}"

unsafe def main (args : List String) : IO Unit := do
  match args with
  | [inp] =>
    let outp := inp ++ ".braced.lean"
    run inp outp
  | [inp, outp] => run inp outp
  | _ =>
    IO.println "用法：lean --run bracenorm.lean <输入.lean> [输出.lean]"
