import Lean
open Lean Elab Command

/-!
# Brace —— Lean 4 花括号方言对接器（可复用模块）

用显式 `{ }` + `;` / `,` 完全替代布局敏感语法。**无关键字后缀**：
所有形如 `match ... with { ... }` 的方言写法与原生写法自动共存
（解析器按最长匹配派发，带花括号的形式吃得更长自动胜出，原生形式自动回退）。

用法：`import Brace`。

覆盖（左侧方言 ⇄ 右侧布局敏感的原生写法）：
* `module { c1; c2; ... };`        顶层命令块（亦兼容裸 `{ c1; c2; ... };`）
* `namespace N { ... }`            命名空间块（`section` 同理）
* `mutual { ... }`                 互递归块
* `match e with { p => e; ... }`   match 分支
* `fun { p => e; ... }`            匿名函数分支
* `by { t1; t2; ... }`             策略块
* `{ x := v; y := w; }`            结构体实例值（分号分隔）
* `structure S where { x : T; ... }`  结构体字段
* `{ let x := e; ...; body; }`     `let` / `have` 局部绑定块

原生即免布局：`do { ...; ... }`、`let x := e; ...`、
`if c then { ... } else { ... }`、inductive 的 `|` 分支。

注意事项：
* 所有方言语法基于 `sepBy` 分隔符解析或宏展开建树，**与缩进完全无关**；
* `do { }` 项之间必须写 `;`（否则相邻项会被拼成应用表达式）；
* `by { }`/结构体字面量内部的原生写法仍有列检查（元素列 ≥ 首元素列），
  错列多行请使用方言的 `;` 形式；
* **单字段结构体的花括号必须以 `;` 结尾**（`structure S where { x : Nat; }`），
  否则 `{ x : Nat }` 会按原生的隐式字段解析（这是有意保留的原生语义）。
-/

-- ── 命令级 ────────────────────────────────────────────────

-- 顶层命令块：`module { def a := 1; def b := 2; };`（亦兼容裸 `{ ... }`）
elab "module " "{" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" ";" : command => do
  for c in (cmds : Array (Syntax)) do
    elabCommand c

elab "{" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" : command => do
  for c in (cmds : Array (Syntax)) do
    elabCommand c

-- 命名空间块：`namespace N { def a := 1; def b := 2 }`
elab "namespace " ns:ident " {" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" : command => do
  elabCommand (← `(command| namespace $ns))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end $ns))

-- 具名节块：`section N { ... }`
elab "section " ns:ident " {" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" : command => do
  elabCommand (← `(command| section $ns))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end $ns))

-- 匿名节块：`section { ... }`
elab "section " "{" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" : command => do
  elabCommand (← `(command| section))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end))

-- 互递归块：`mutual { def f ...; def g ... }`
elab "mutual " "{" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" : command => do
  elabCommand (← `(command| mutual $[$cmds:command]* end))

-- 结构体：`structure S where { x : Nat; y : Nat; }`（字段须为 `名字 : 类型`，以 `;` 结尾）
syntax (priority := 500) "structure " ident " where " "{" sepBy(ident " : " term, ";", "; ", allowTrailingSep) "}" : command
macro_rules
  | `(structure $id:ident where { $[$ns:ident : $ts:term];* }) =>
    `(command| structure $id:ident where $[($ns:ident : $ts:term)]*)

-- ── 术语级 ────────────────────────────────────────────────

-- 策略块：`by { t1; t2; t3; }`（同形时优先于原生 by { }，语义相同）
syntax (name := braceBy) (priority := 2000) "by " "{" sepBy(tactic, ";", "; ", allowTrailingSep) "}" : term
macro_rules (kind := braceBy)
  | `(by { $[$ts:tactic];* }) => `(by $[$ts:tactic];*)

-- 结构体实例值：`{ x := 1; y := 2; }`（分号分隔，与原生逗号字面量自动区分）
syntax (name := semiStructLit) (priority := 2000) "{" sepBy(ident " := " term, ";", "; ", allowTrailingSep) "}" : term
macro_rules (kind := semiStructLit)
  | `({ $[$ns:ident := $vs:term];* }) => `({ $[$ns:ident := $vs:term],* })

-- match：`match e with { 0 => 1; n + 1 => n; }`
syntax "match " term " with " "{" sepBy(term " => " term, ";", "; ", allowTrailingSep) "}" : term
macro_rules
  | `(match $e with { $[$ps => $es];* }) => `(match ($e) with $[| $ps => $es]*)

-- 匿名函数：`fun { 0 => 0; n + 1 => n; }`（原生 `fun { x } => ...` 隐式绑定器不受影响）
syntax "fun " "{" sepBy(term " => " term, ";", "; ", allowTrailingSep) "}" : term
macro_rules
  | `(fun { $[$ps => $es];* }) => `(fun $[| $ps => $es]*)

-- 局部绑定块：`{ let x := e; ...; body; }` / `{ have h : T := p; ...; body; }`
syntax (name := braceLetBlock) (priority := 2000) "{" "let " letDecl "; " term ";"? "}" : term
macro_rules (kind := braceLetBlock)
  | `({ let $d:letDecl ; $body:term $[;]? }) => `(let $d:letDecl ; $body)

syntax (name := braceHaveBlock) (priority := 2000) "{" "have " letDecl "; " term ";"? "}" : term
macro_rules (kind := braceHaveBlock)
  | `({ have $d:letDecl ; $body:term $[;]? }) => `(have $d:letDecl ; $body)
