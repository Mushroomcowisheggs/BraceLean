import Lean
open Lean Elab Command

/-!
# Brace —— Lean 4 花括号方言对接器（可复用模块）

用显式 `{ }` + `;` / `,` 完全替代布局敏感语法。全部语法均基于
`sepBy`（无列检查）或宏展开（构造语法树），因此**与缩进无关**。

用法：`import Brace`（或把本文件内容内联到你的文件顶部）。

覆盖：
* `block' { c1; c2; ... }`        顶层命令序列（花括号+分号）
* `namespace' N { ... }`          命名空间块
* `section' N { ... }` / `section' { ... }`  节块
* `mutual' { ... }`               互递归块
* `match' e with { p => e; ... }` match 分支
* `fun' { p => e; ... }`          匿名函数分支
* `structure' S where { x : Nat; y : Nat }`  结构体字段
原生免布局（无需方言）：`do { ...; ... }`、`by { ...; ... }`、
`let x := 1; ...`、`if c then { ... } else { ... }`、inductive 的 `|` 分支、
结构体字面量 `{ x := 1, y := 2 }`。
-/

-- ── 命令级 ────────────────────────────────────────────────

-- 顶层命令序列：`block' { def a := 1; def b := 2; }`
elab "block' " "{" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" : command => do
  for c in (cmds : Array (Syntax)) do
    elabCommand c

-- 命名空间块：`namespace' N { def a := 1; def b := 2 }`
elab "namespace' " ns:ident " {" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" : command => do
  elabCommand (← `(command| namespace $ns))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end $ns))

-- 具名节块：`section' N { ... }`
elab "section' " ns:ident " {" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" : command => do
  elabCommand (← `(command| section $ns))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end $ns))

-- 匿名节块：`section' { ... }`
elab "section' " "{" cmds:sepBy(command, ";", "; ", allowTrailingSep) "}" : command => do
  elabCommand (← `(command| section))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end))

/-- 互递归块：`mutual' { def f ...; def g ... }` -/
syntax "mutual' " "{" sepBy(command, ";", "; ", allowTrailingSep) "}" : command
macro_rules
  | `(mutual' { $[$cmds:command];* }) => `(command| mutual $[$cmds:command]* end)

/-- 结构体：`structure' S where { x : Nat; y : Nat }`（字段须为 `名字 : 类型`） -/
syntax "structure' " ident " where " "{" sepBy(ident " : " term, ";", "; ", allowTrailingSep) "}" : command
macro_rules
  | `(structure' $id:ident where { $[$ns:ident : $ts:term];* }) =>
    `(structure $id:ident where $[($ns:ident : $ts:term)]*)

-- ── 术语级 ────────────────────────────────────────────────

/-- 策略块：`by' { t1; t2; t3; }`（原生 `by { }` 内部有列检查，本形式完全免布局） -/
syntax "by' " "{" sepBy(tactic, ";", "; ", allowTrailingSep) "}" : term
macro_rules
  | `(by' { $[$ts:tactic];* }) => `(by $[$ts:tactic];*)

/-- 结构体实例值：`struct' { x := 1; y := 2; }`（原生 `{ }` 字面量有列检查，本形式完全免布局） -/
syntax "struct' " "{" sepBy(ident " := " term, ";", "; ", allowTrailingSep) "}" : term
macro_rules
  | `(struct' { $[$ns:ident := $vs:term];* }) => `({ $[$ns:ident := $vs:term],* })

/-- match：`match' e with { 0 => 1; n + 1 => n; }` -/
syntax "match' " term " with " "{" sepBy(term " => " term, ";", "; ", allowTrailingSep) "}" : term
macro_rules
  | `(match' $e with { $[$ps => $es];* }) => `(match ($e) with $[| $ps => $es]*)

/-- 匿名函数：`fun' { 0 => 0; n + 1 => n }` -/
syntax "fun' " "{" sepBy(term " => " term, ";", "; ", allowTrailingSep) "}" : term
macro_rules
  | `(fun' { $[$ps => $es];* }) => `(fun $[| $ps => $es]*)
