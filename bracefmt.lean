import Lean

/-!
# bracefmt —— BraceLean 代码格式化器

按幽魂钐式风格重排花括号方言代码的换行、空格与缩进：
* 4 空格缩进（`indent_style = space`, `indent_size = 4`）
* LF 换行与末尾换行
* K&R / 1TBS 花括号风格：`{` 不换行、
  `} else {` 同行（、
  块内容缩进、花括号自身不缩进
* 短对象初始化器 `{ x := 0; y := 0; }` 与单条短 `by { rfl }` 保持单行
* 顶层 `{ ... }` 之前的 `import` / 方言外壳原样保留，所有注释与空行节奏保留。

用法：
    lean --run bracefmt.lean <输入.lean> [输出.lean]
-/

namespace BraceFmt

structure Config where
  indentSize       : Nat := 4
  maxInlineStruct  : Nat := 68
  maxInlineBy      : Nat := 40
  deriving Inhabited

inductive TokKind where
  | lbrace
  | rbrace
  | semi
  | lineComment
  | blockComment
  | other
  deriving BEq, Inhabited

structure Tok where
  kind           : TokKind
  text           : String
  spaceBefore    : Bool
  newlinesBefore : Nat
  lo             : Nat := 0
  hi             : Nat := 0
  deriving Inhabited

-- ── 词法扫描（保留字符串、字符字面量、转义标识符与嵌套注释） ──

private def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def isDelim (c : Char) : Bool :=
  c == '{' || c == '}' || c == ';'

private def scanString (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut j := i + 1
  while j < cs.size do
    let c := cs[j]!
    if c == '\\' then
      j := j + 2
    else if c == '"' then
      return j + 1
    else
      j := j + 1
  j

private def scanCharLit (cs : Array Char) (i : Nat) : Option Nat :=
  if i + 1 >= cs.size then none
  else if cs[i + 1]! == '\\' then
    if i + 3 < cs.size && cs[i + 3]! == '\'' then some (i + 4)
    else none
  else if i + 2 < cs.size && cs[i + 2]! == '\'' then
    some (i + 3)
  else
    none

private def scanGuillemet (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut j := i + 1
  while j < cs.size do
    if cs[j]! == '»' then return j + 1
    j := j + 1
  j

private def scanBlockComment (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut j := i + 2
  let mut depth := 1
  while j < cs.size && depth > 0 do
    if j + 1 < cs.size && cs[j]! == '/' && cs[j + 1]! == '-' then
      depth := depth + 1
      j := j + 2
    else if j + 1 < cs.size && cs[j]! == '-' && cs[j + 1]! == '/' then
      depth := depth - 1
      j := j + 2
    else
      j := j + 1
  j

private def sliceChars (cs : Array Char) (lo hi : Nat) : String := Id.run do
  let mut s := ""
  for k in [lo:hi] do
    s := s.push cs[k]!
  s

def tokenize (src : String) : Array Tok := Id.run do
  let cs := src.toList.toArray
  let mut toks : Array Tok := #[]
  let mut i := 0
  let mut spaceBefore := false
  let mut newlinesBefore := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '\n' then
      newlinesBefore := newlinesBefore + 1
      spaceBefore := true
      i := i + 1
    else if c == ' ' || c == '\t' || c == '\r' then
      spaceBefore := true
      i := i + 1
    else if c == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
      let start := i
      i := i + 2
      while i < cs.size && cs[i]! != '\n' do
        i := i + 1
      toks := toks.push ⟨.lineComment, sliceChars cs start i, spaceBefore, newlinesBefore, start, i⟩
      spaceBefore := false
      newlinesBefore := 0
    else if c == '/' && i + 1 < cs.size && cs[i + 1]! == '-' then
      let start := i
      i := scanBlockComment cs i
      toks := toks.push ⟨.blockComment, sliceChars cs start i, spaceBefore, newlinesBefore, start, i⟩
      spaceBefore := false
      newlinesBefore := 0
    else if c == '{' then
      toks := toks.push ⟨.lbrace, "{", spaceBefore, newlinesBefore, i, i + 1⟩
      spaceBefore := false
      newlinesBefore := 0
      i := i + 1
    else if c == '}' then
      toks := toks.push ⟨.rbrace, "}", spaceBefore, newlinesBefore, i, i + 1⟩
      spaceBefore := false
      newlinesBefore := 0
      i := i + 1
    else if c == '<' && i + 2 < cs.size && cs[i + 1]! == ';' && cs[i + 2]! == '>' then
      toks := toks.push ⟨.other, "<;>", spaceBefore, newlinesBefore, i, i + 3⟩
      spaceBefore := false
      newlinesBefore := 0
      i := i + 3
    else if c == ';' then
      toks := toks.push ⟨.semi, ";", spaceBefore, newlinesBefore, i, i + 1⟩
      spaceBefore := false
      newlinesBefore := 0
      i := i + 1
    else
      let start := i
      while i < cs.size do
        let ch := cs[i]!
        if isWsChar ch || isDelim ch then
          break
        if ch == '<' && i + 2 < cs.size && cs[i + 1]! == ';' && cs[i + 2]! == '>' then
          break
        if ch == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
          break
        if ch == '/' && i + 1 < cs.size && cs[i + 1]! == '-' then
          break
        if ch == '"' then
          i := scanString cs i
        else if ch == '«' then
          i := scanGuillemet cs i
        else if ch == '\'' then
          match scanCharLit cs i with
          | some next => i := next
          | none => i := i + 1
        else
          i := i + 1
      toks := toks.push ⟨.other, sliceChars cs start i, spaceBefore, newlinesBefore, start, i⟩
      spaceBefore := false
      newlinesBefore := 0
  toks

-- ── 定位顶层花括号命令块（跳过头部 import 与方言外壳） ──────

private def updateBrackets (s : String) (paren brack : Int) : Int × Int := Id.run do
  let cs := s.toList.toArray
  let mut p := paren
  let mut b := brack
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '"' then
      i := scanString cs i
    else if c == '«' then
      i := scanGuillemet cs i
    else if c == '\'' then
      match scanCharLit cs i with
      | some next => i := next
      | none => i := i + 1
    else
      if c == '(' then p := p + 1
      else if c == ')' && p > 0 then p := p - 1
      else if c == '[' then b := b + 1
      else if c == ']' && b > 0 then b := b - 1
      i := i + 1
  (p, b)

private def startsWithAt (cs : Array Char) (i : Nat) (s : String) : Bool := Id.run do
  let target := s.toList.toArray
  if i + target.size > cs.size then return false
  for k in [0:target.size] do
    if cs[i + k]! != target[k]! then return false
  true

/-- 找到第一个位于括号深度为 0、且成对闭合的顶层 `module { ... };` 或 `{ ... };` 区间（返回：起始索引、左花括号索引、结束索引（含可选尾随 `;`）） -/
private def findTopLevelBraceSpan (src : String) : Option (Nat × Nat × Nat) := Id.run do
  let cs := src.toList.toArray
  let mut i := 0
  let mut paren : Int := 0
  let mut brack : Int := 0
  let mut atLineStart := true
  while i < cs.size do
    let c := cs[i]!
    if c == '\n' then
      atLineStart := true
      i := i + 1
    else if c == ' ' || c == '\t' || c == '\r' then
      i := i + 1
    else if c == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
      i := i + 2
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if c == '/' && i + 1 < cs.size && cs[i + 1]! == '-' then
      i := scanBlockComment cs i
      atLineStart := false
    else if c == '"' then
      i := scanString cs i
      atLineStart := false
    else if c == '«' then
      i := scanGuillemet cs i
      atLineStart := false
    else if c == '\'' then
      match scanCharLit cs i with
      | some next => i := next
      | none => i := i + 1
      atLineStart := false
    else if c == '(' then
      paren := paren + 1
      atLineStart := false
      i := i + 1
    else if c == ')' then
      if paren > 0 then paren := paren - 1
      atLineStart := false
      i := i + 1
    else if c == '[' then
      brack := brack + 1
      atLineStart := false
      i := i + 1
    else if c == ']' then
      if brack > 0 then brack := brack - 1
      atLineStart := false
      i := i + 1
    else if paren == 0 && brack == 0 && atLineStart &&
            (c == '{' || (startsWithAt cs i "module" && i + 6 < cs.size && isWsChar cs[i + 6]!)) then
      let start := i
      let mut bracePos := i
      if c != '{' then
        let mut j := i + 6
        while j < cs.size && (cs[j]! == ' ' || cs[j]! == '\t' || cs[j]! == '\r' || cs[j]! == '\n') do
          j := j + 1
        if j < cs.size && cs[j]! == '{' then
          bracePos := j
        else
          atLineStart := false
          i := i + 1
          continue
      let mut depth : Nat := 1
      i := bracePos + 1
      while i < cs.size && depth > 0 do
        let ch := cs[i]!
        if ch == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
          i := i + 2
          while i < cs.size && cs[i]! != '\n' do i := i + 1
        else if ch == '/' && i + 1 < cs.size && cs[i + 1]! == '-' then
          i := scanBlockComment cs i
        else if ch == '"' then
          i := scanString cs i
        else if ch == '«' then
          i := scanGuillemet cs i
        else if ch == '\'' then
          match scanCharLit cs i with
          | some next => i := next
          | none => i := i + 1
        else if ch == '{' then
          depth := depth + 1
          i := i + 1
        else if ch == '}' then
          depth := depth - 1
          i := i + 1
        else
          i := i + 1
      if depth == 0 then
        -- 吸收紧跟在最外层 `}` 后的可选 `;`
        let mut endIdx := i
        let mut k := i
        while k < cs.size && (cs[k]! == ' ' || cs[k]! == '\t') do
          k := k + 1
        if k < cs.size && cs[k]! == ';' then
          endIdx := k + 1
        return some (start, bracePos, endIdx)
      else
        return none
    else
      atLineStart := false
      i := i + 1
  none

-- ── 括号树结构 ──────────────────────────────────────────────

mutual
inductive Elem where
  | tok   (t : Tok)
  | block (items : Array Item) (trailingComments : Array Tok) (hadSemi : Bool) (spaceBefore : Bool) (rawLo : Nat) (rawHi : Nat)
  deriving Inhabited

structure Item where
  elems       : Array Elem
  blankBefore : Bool := false
  deriving Inhabited
end

/-- 从 `pos`（指向 `{` 之后）解析到匹配的 `}` -/
partial def parseBlock (toks : Array Tok) (pos : Nat) : Array Item × Array Tok × Bool × Nat × Nat := Id.run do
  let mut items : Array Item := #[]
  let mut cur : Array Elem := #[]
  let mut curBlank := false
  let mut pendingBlank := false
  let mut hadSemi := false
  let mut paren : Int := 0
  let mut brack : Int := 0
  let mut i := pos
  while i < toks.size do
    let t := toks[i]!
    match t.kind with
    | .rbrace =>
      if !cur.isEmpty then
        let onlyComments := cur.all fun
          | .tok tk => tk.kind == .lineComment || tk.kind == .blockComment
          | _ => false
        if onlyComments then
          let cs := cur.filterMap fun
            | .tok tk => some tk
            | _ => none
          return (items, cs, hadSemi, i + 1, t.lo)
        else
          items := items.push ⟨cur, curBlank⟩
      return (items, #[], hadSemi, i + 1, t.lo)
    | .semi =>
      if paren > 0 || brack > 0 then
        cur := cur.push (.tok t)
      else
        hadSemi := true
        if !cur.isEmpty then
          items := items.push ⟨cur, curBlank⟩
          cur := #[]
          curBlank := false
        if t.newlinesBefore ≥ 2 then
          pendingBlank := true
      i := i + 1
    | .lbrace =>
      if cur.isEmpty then
        curBlank := pendingBlank || t.newlinesBefore ≥ 2
        pendingBlank := false
      let (subItems, subTrail, subSemi, nextI, closeLo) := parseBlock toks (i + 1)
      cur := cur.push (.block subItems subTrail subSemi t.spaceBefore t.hi closeLo)
      i := nextI
    | _ =>
      if cur.isEmpty then
        curBlank := pendingBlank || t.newlinesBefore ≥ 2
        pendingBlank := false
      if t.kind == .other then
        let (p', b') := updateBrackets t.text paren brack
        paren := p'
        brack := b'
      cur := cur.push (.tok t)
      i := i + 1
  if !cur.isEmpty then
    items := items.push ⟨cur, curBlank⟩
  let endPos := if toks.isEmpty then 0 else toks[toks.size - 1]!.hi
  (items, #[], hadSemi, i, endPos)

-- ── 排版辅助判断 ────────────────────────────────────────────

private def mkIndent (cfg : Config) (level : Nat) : String :=
  String.ofList (List.replicate (level * cfg.indentSize) ' ')

private def isCommentElem : Elem → Bool
  | .tok t => t.kind == .lineComment || t.kind == .blockComment
  | _ => false

private def hasNestedBlock (elems : Array Elem) : Bool :=
  elems.any fun
    | .block .. => true
    | _ => false

private def hasComment (elems : Array Elem) : Bool :=
  elems.any isCommentElem

private def isBlockKeyword (w : String) : Bool :=
  w == "namespace" || w == "section" || w == "mutual" || w == "where" ||
  w == "do" || w == "then" || w == "else" || w == "with" ||
  w == "fun" || w == "by" || w == ":="

private def firstNonCommentTok (elems : Array Elem) : Option Tok :=
  elems.findSome? fun
    | .tok t => if t.kind == .other then some t else none
    | _ => none

private def isStructAssignItem (elems : Array Elem) : Bool :=
  match firstNonCommentTok elems with
  | some t =>
    t.text != "let" && t.text != "have" &&
    elems.any fun
      | .tok tk => tk.kind == .other && tk.text == ":="
      | _ => false
  | none => false

private def lastElemIsBlock (elems : Array Elem) : Bool :=
  if elems.isEmpty then false
  else
    match elems[elems.size - 1]! with
    | .block .. => true
    | _ => false

private def itemHasBlankBefore (elems : Array Elem) : Bool :=
  if elems.isEmpty then false
  else
    match elems[0]! with
    | .tok t => t.newlinesBefore ≥ 2
    | .block .. => false

private def itemStartsWithLetOrHave (elems : Array Elem) : Bool :=
  match firstNonCommentTok elems with
  | some t => t.text == "let" || t.text == "have"
  | none => false

/-- 判断该项是否为 `def/theorem/... := let/have ...` 形式，若是则返回 `:=` 之后的拆分点索引 -/
private def findDefLetBreak (elems : Array Elem) : Option Nat := Id.run do
  let some first := firstNonCommentTok elems | return none
  let isDecl := first.text == "def" || first.text == "theorem" || first.text == "lemma" ||
                first.text == "instance" || first.text == "example" || first.text == "private" ||
                first.text == "protected" || first.text == "partial" || first.text == "unsafe"
  if !isDecl then return none
  let mut seenAssign := false
  for k in [0:elems.size] do
    match elems[k]! with
    | .tok t =>
      if !seenAssign && t.text == ":=" then
        seenAssign := true
      else if seenAssign && t.kind == .other then
        if t.text == "let" || t.text == "have" then
          return some k
        else
          return none
    | .block .. =>
      if seenAssign then return none
  none

/-- 将单行元素列表拼成字符串（规范化水平空白） -/
private def renderInlineElems (elems : Array Elem) : String := Id.run do
  let mut out := ""
  let mut first := true
  for e in elems do
    match e with
    | .tok t =>
      if !first then
        if t.spaceBefore || t.newlinesBefore > 0 then
          out := out ++ " "
      out := out ++ t.text
      first := false
    | .block .. =>
      first := false
  out

private def renderInlineBlock (items : Array Item) (hadSemi : Bool) (addTrailingSemi : Bool) : String := Id.run do
  if items.isEmpty then return "{}"
  let mut parts : Array String := #[]
  for it in items do
    parts := parts.push (renderInlineElems it.elems)
  let sep := if hadSemi then "; " else " "
  let body := String.intercalate sep parts.toList
  let trail := if hadSemi && addTrailingSemi then ";" else ""
  "{ " ++ body ++ trail ++ " }"

/-- 判断块是否应保持单行，返回 `some 单行文本` 或 `none`（展开多行） -/
private def tryInlineBlock (cfg : Config) (prevWord : String) (prevPrevWord : String)
    (items : Array Item) (trailingComments : Array Tok) (hadSemi : Bool) : Option String :=
  if !trailingComments.isEmpty then none
  else if items.any (fun it => hasNestedBlock it.elems || hasComment it.elems) then none
  else if items.isEmpty then some "{}"
  else
    -- 1. 既无分号、前词又不是块关键字：如隐式绑定 `{α : Type}`、子类型 `{ n : Nat // n > 0 }`、逗号结构体 `{ x := 1, y := 2 }`
    if !hadSemi && !isBlockKeyword prevWord && prevWord != "structure" then
      let body := renderInlineElems items[0]!.elems
      if body.length ≤ cfg.maxInlineStruct then
        some ("{ " ++ body ++ " }")
      else none
    -- 2. 单条短 `by { rfl }`
    else if prevWord == "by" && items.size == 1 then
      let s := renderInlineBlock items false false
      if s.length ≤ cfg.maxInlineBy then some s else none
    -- 3. 对象初始化器 / 结构体字面量 `:= { x := 0; y := 0; }`（csharp_new_line_before_members_in_object_initializers = false）
    else if prevWord == ":=" && prevPrevWord != "fun" && items.all (fun it => isStructAssignItem it.elems) then
      let s := renderInlineBlock items true true
      if s.length ≤ cfg.maxInlineStruct then some s else none
    else
      none

private def hasLayoutTactic (items : Array Item) : Bool :=
  items.any fun it =>
    let hasBar := it.elems.any fun
      | .tok t => t.kind == .other && t.text == "|"
      | _ => false
    let hasArrow := it.elems.any fun
      | .tok t => t.kind == .other && t.text == "=>"
      | _ => false
    let hasBullet := it.elems.any fun
      | .tok t => t.kind == .other && t.text == "·"
      | _ => false
    let startsBarOrCase := match firstNonCommentTok it.elems with
      | some t => t.text == "|" || t.text == "case"
      | none => false
    (hasBar && hasArrow) || hasBullet || startsBarOrCase

private def leadingSpaces (s : String) : Nat := Id.run do
  let mut n : Nat := 0
  for c in s.toList do
    if c == ' ' then n := n + 1
    else if c == '\t' then n := n + 4
    else break
  return n

private def trimRightSpaces (s : String) : String :=
  s.trimAsciiEnd.toString

private def isLayoutStructure (elems : Array Elem) : Bool := Id.run do
  let some first := firstNonCommentTok elems | return false
  if first.text != "structure" then return false
  let mut seenWhere := false
  for e in elems do
    match e with
    | .tok t =>
      if t.kind == .other && t.text == "where" then
        seenWhere := true
    | .block .. =>
      if seenWhere then return false
  seenWhere

private def elemSpanLo (e : Elem) : Option Nat :=
  match e with
  | .tok t => some t.lo
  | .block _ _ _ _ rawLo _ => if rawLo > 0 then some (rawLo - 1) else some 0

private def elemSpanHi (e : Elem) : Option Nat :=
  match e with
  | .tok t => some t.hi
  | .block _ _ _ _ _ rawHi => some (rawHi + 1)

/-- 保留原生布局敏感项（如带参数的 `structure S (A : Type) where ...`）的内部相对缩进 -/
private def reindentRawItem (cfg : Config) (level : Nat) (rawItem : String) (addSemi : Bool) : String := Id.run do
  let rawLines := rawItem.splitOn "\n"
  let arr := rawLines.toArray
  let mut lo := 0
  let mut hi := arr.size
  while lo < hi && (arr[lo]!).trimAscii.toString.isEmpty do
    lo := lo + 1
  while hi > lo && (arr[hi - 1]!).trimAscii.toString.isEmpty do
    hi := hi - 1
  if lo >= hi then
    return ""
  -- 首行（从 item 首个 token 起）直接以 `level` 缩进；后续行按最小非空缩进对齐到 `level + 1`
  let target0 := mkIndent cfg level
  let targetSub := mkIndent cfg (level + 1)
  let mut minSub : Option Nat := none
  for k in [lo + 1 : hi] do
    let line := arr[k]!
    if !line.trimAscii.toString.isEmpty then
      let ind := leadingSpaces line
      minSub := match minSub with
        | none => some ind
        | some m => some (Nat.min m ind)
  let baseSub := minSub.getD 0
  let mut out := target0 ++ (trimRightSpaces arr[lo]!).trimAsciiStart.toString
  for k in [lo + 1 : hi] do
    let line := trimRightSpaces arr[k]!
    if line.isEmpty then
      out := out ++ "\n" ++ targetSub
    else
      let dropped := String.ofList (line.toList.drop baseSub)
      out := out ++ "\n" ++ targetSub ++ dropped
  if addSemi then
    out := out ++ ";"
  out

/-- 保留布局敏感 `by { ... }` 块内的相对缩进，仅将基准缩进对齐到 `level + 1` -/
private def reindentRawBlock (cfg : Config) (level : Nat) (rawBody : String) : String := Id.run do
  let rawLines := rawBody.splitOn "\n"
  let mut lo := 0
  let mut hi := rawLines.length
  let arr := rawLines.toArray
  while lo < hi && (arr[lo]!).trimAscii.toString.isEmpty do
    lo := lo + 1
  while hi > lo && (arr[hi - 1]!).trimAscii.toString.isEmpty do
    hi := hi - 1
  if lo >= hi then
    return "{}"
  let mut minInd : Option Nat := none
  for k in [lo:hi] do
    let line := arr[k]!
    if !line.trimAscii.toString.isEmpty then
      let ind := leadingSpaces line
      minInd := match minInd with
        | none => some ind
        | some m => some (Nat.min m ind)
  let base := minInd.getD 0
  let target := mkIndent cfg (level + 1)
  let mut out := "{\n"
  for k in [lo:hi] do
    let line := trimRightSpaces arr[k]!
    if line.isEmpty then
      out := out ++ target ++ "\n"
    else
      let dropped := String.ofList (line.toList.drop base)
      out := out ++ target ++ dropped ++ "\n"
  out ++ mkIndent cfg level ++ "}"

-- ── 递归格式化输出 ──────────────────────────────────────────

mutual

partial def formatItem (cfg : Config) (blockChars : Array Char) (level : Nat) (elems : Array Elem) (needSemi : Bool)
    (isStructBody : Bool) : String := Id.run do
  -- 先把项开头的独立注释行拆出来
  let mut idx := 0
  let mut out := ""
  while idx < elems.size do
    match elems[idx]! with
    | .tok t =>
      if t.kind == .lineComment || t.kind == .blockComment then
        out := out ++ mkIndent cfg level ++ t.text ++ "\n"
        idx := idx + 1
      else
        break
    | _ => break

  if idx >= elems.size then
    return out

  -- 再把项末尾的尾随注释拆出来，避免分号被推到注释下一行
  let mut stopIdx := elems.size
  let mut tailComments : Array Tok := #[]
  while stopIdx > idx do
    match elems[stopIdx - 1]! with
    | .tok t =>
      if t.kind == .lineComment || t.kind == .blockComment then
        tailComments := #[t] ++ tailComments
        stopIdx := stopIdx - 1
      else
        break
    | _ => break

  let rest := elems.extract idx stopIdx
  if isLayoutStructure rest then
    match elemSpanLo rest[0]!, elemSpanHi rest[rest.size - 1]! with
    | some rLo, some rHi =>
      let mut res := out ++ reindentRawItem cfg level (sliceChars blockChars rLo rHi) true
      for tc in tailComments do
        if tc.newlinesBefore > 0 then
          res := res ++ "\n" ++ mkIndent cfg level ++ tc.text
        else
          res := res ++ " " ++ tc.text
      return res
    | _, _ => pure ()

  let breakAt? := findDefLetBreak rest

  out := out ++ mkIndent cfg level
  let mut first := true
  let mut prevWord := ""
  let mut prevPrevWord := ""
  let mut curLevel := level
  let mut endedWithMultilineBlock := false

  for k in [0:rest.size] do
    if breakAt? == some k then
      curLevel := level + 1
      out := out ++ "\n" ++ mkIndent cfg curLevel
      first := true

    match rest[k]! with
    | .tok t =>
      endedWithMultilineBlock := false
      if t.kind == .lineComment then
        out := out ++ " " ++ t.text ++ "\n" ++ mkIndent cfg curLevel
        first := true
      else if t.kind == .blockComment then
        if !first then out := out ++ " "
        out := out ++ t.text
        first := false
      else
        if !first && t.kind != .semi then
          if t.spaceBefore || t.newlinesBefore > 0 then
            out := out ++ " "
        out := out ++ t.text
        prevPrevWord := prevWord
        prevWord := t.text
        first := false
    | .block subItems subTrail subSemi spaceBefore rawLo rawHi =>
      let isStructSub := prevWord == "where" && prevPrevWord != ""
      if prevWord == "by" && hasLayoutTactic subItems then
        if !first then
          out := out ++ " "
        out := out ++ reindentRawBlock cfg curLevel (sliceChars blockChars rawLo rawHi)
        first := false
        endedWithMultilineBlock := true
      else
        match tryInlineBlock cfg prevWord prevPrevWord subItems subTrail subSemi with
        | some inlineStr =>
          if !first && (spaceBefore || isBlockKeyword prevWord) then
            out := out ++ " "
          out := out ++ inlineStr
          first := false
          endedWithMultilineBlock := false
        | none =>
          if !first then
            out := out ++ " "
          out := out ++ formatBlock cfg blockChars curLevel subItems subTrail isStructSub
          first := false
          endedWithMultilineBlock := true
      prevPrevWord := prevWord
      prevWord := "}"

  if isStructBody || needSemi || !endedWithMultilineBlock then
    out := out ++ ";"

  for tc in tailComments do
    if tc.newlinesBefore > 0 then
      out := out ++ "\n" ++ mkIndent cfg level ++ tc.text
    else
      out := out ++ " " ++ tc.text

  out

partial def formatBlock (cfg : Config) (blockChars : Array Char) (level : Nat)
    (items : Array Item) (trailingComments : Array Tok) (isStructBody : Bool) : String := Id.run do
  if items.isEmpty && trailingComments.isEmpty then
    return "{}"
  let mut out := "{\n"
  let mut inLetChain := false
  for idx in [0:items.size] do
    let it := items[idx]!
    let isLast := idx + 1 == items.size
    let itemLevel :=
      if inLetChain then level + 2
      else level + 1

    if idx > 0 && !inLetChain && it.blankBefore then
      out := out ++ mkIndent cfg itemLevel ++ "\n"

    let startsDefLet := (findDefLetBreak it.elems).isSome
    let needSemi := !isLast || isStructBody
    out := out ++ formatItem cfg blockChars itemLevel it.elems needSemi isStructBody ++ "\n"

    if startsDefLet then
      inLetChain := true
    else if inLetChain then
      if !itemStartsWithLetOrHave it.elems then
        inLetChain := false

  for c in trailingComments do
    out := out ++ mkIndent cfg (level + 1) ++ c.text ++ "\n"

  out := out ++ mkIndent cfg level ++ "}"
  out

end

/-- 格式化整份 BraceLean 源码（仅重排顶层 `module { ... };` / `{ ... }` 方言块，保留头部 import 与外壳） -/
def formatSource (cfg : Config) (rawSrc : String) : String :=
  let src := rawSrc.crlfToLf
  match findTopLevelBraceSpan src with
  | none => src
  | some (lo, bracePos, hi) =>
    let cs := src.toList.toArray
    let prefixStr := sliceChars cs 0 lo
    let blockStr := sliceChars cs bracePos hi
    let suffixStr := sliceChars cs hi cs.size
    let blockChars := blockStr.toList.toArray
    let toks := tokenize blockStr
    if toks.isEmpty || toks[0]!.kind != .lbrace then
      src
    else
      let (items, trail, _, _, _) := parseBlock toks 1
      let formatted := "module " ++ formatBlock cfg blockChars 0 items trail false ++ ";"
      let trimmedSuffix := suffixStr.trimAsciiEnd.toString
      let tail := if trimmedSuffix.isEmpty then "\n" else trimmedSuffix ++ "\n"
      prefixStr ++ formatted ++ tail

end BraceFmt

def main (args : List String) : IO Unit := do
  match args with
  | [inp] =>
    let src ← IO.FS.readFile ⟨inp⟩
    IO.print (BraceFmt.formatSource {} src)
  | [inp, outp] =>
    let src ← IO.FS.readFile ⟨inp⟩
    let out := BraceFmt.formatSource {} src
    IO.FS.writeFile ⟨outp⟩ out
    IO.println s!"已格式化：{outp}"
  | _ =>
    IO.println "用法：lean --run bracefmt.lean <输入.lean> [输出.lean]"
