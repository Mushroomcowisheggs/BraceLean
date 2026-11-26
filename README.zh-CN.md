# BraceLean —— Lean 4 花括号方言工具集

> English version: [README.md](README.md)

把 Lean 4 的布局敏感语法（缩进承载结构）改写为显式花括号 + 分号风格。
两件工具：

| 工具 | 文件 | 作用 |
|---|---|---|
| **对接器** | [Brace.lean](Brace.lean) | 可复用模块：`import Brace` 后可直接手写花括号方言 |
| **一键规范器** | [bracenorm.lean](bracenorm.lean) | 把标准布局风格的 `.lean` 文件自动转换为花括号方言 |

环境：Lean 4.36.0（其他版本未实测）。

## 对接器用法

```sh
lean -o Brace.olean Brace.lean      # 一次性编译出 .olean
lean 你的文件.lean                   # 需让 LEAN_PATH 指向本目录（含 Brace.olean）
```

之后在文件里 `import Brace`，即可使用：

| 方言语法 | 替代的布局敏感写法 |
|---|---|
| `block' { c1; c2; ... }` | 顶层命令序列 |
| `namespace' N { ... }` / `section' [N] { ... }` | `namespace ... end` |
| `mutual' { ... }` | `mutual ... end` |
| `match' e with { p => e; ... }` | `match ... with \| ...` |
| `fun' { p => e; ... }` | `fun \| ...` |
| `by' { t1; t2; ... }` | `by` 策略块 |
| `struct' { x := v; ... }` | 结构体实例值 `{ x := v, ... }` |
| `structure' S where { x : T; ... }` | `structure` 字段 |

原生即免布局、直接使用：`do { ...; ... }`、`let x := e; ...`、
`if c then { ... } else { ... }`、`for ... do { ... }`、inductive 的 `|` 分支。

要点：

- 所有方言语法都基于 `sepBy` 分隔符解析或宏展开建树，**与缩进完全无关**；
- `do { }` 项之间**必须写 `;`**（否则相邻项会被拼成应用表达式）；
- `do` 项/花括号分支内部原生免布局（`withoutPosition`），但 `by { }` 与结构体
  字面量 `{ }` 内部仍有列检查（元素列 ≥ 首元素列）——所以多行错列场景用
  `by'` / `struct'`；
- `{ }` 字面量用逗号、方言 `struct'` 用分号，与 `where` 糖的习惯恰好相反，别记混。

手写示例见 [examples/dialect_demo.lean](examples/dialect_demo.lean)（全文件缩进
随意、注释任意穿插，7 项 `#eval` 全部正确）。

## 一键规范器用法

```sh
lean --run bracenorm.lean <输入.lean> [输出.lean]
# 省略输出路径时写入 <输入>.braced.lean
```

算法：整文件解析成语法树 → **插入式文本改写**（只在记号边界插入 `{ }`/`;`、
替换 `where`/`|`/`end` 等少数关键字记号）→ 原文与注释逐字节保留。
不移动任何记号的列位置，显式分隔符只会放松解析约束，因此转换**保语义**。

转换表：

* 顶层命令序列 → `block' { c1; c2; ... }`
* `namespace N ... end` → `namespace' N { ... }`（`section` 同理）
* `mutual ... end` → `mutual' { ... }`
* `do` 布局块 → 原生 `do { ...; ... }`
* `by` 策略块 → `by' { ...; ... }`
* `match`/`fun` 分支 → `match'`/`fun'`
* `where` 结构实例 → `struct' { x := v; ... }`
* `structure` 字段 → `structure' S where { x : T; ... }`
* 方程定义 `def f : T | p => e` → `def f : T := fun' { p => e }`
* `let`/`have` 布局链 → 分号形式

输出文件自包含（方言外壳内联在文件头，只需 `import Lean`），可直接
`lean 输出.lean` 编译。

无法安全转换的构造只发警告并保持原样（仍布局敏感）：letRec/`where` 子句、
computedField、带 `extends`/`deriving`/默认值的 structure、含或模式的分支、
`match h : e` 带名判别式。文件自带的 import（含第三方库记号）按头部
imports 建解析环境，正常支持。

## 验证记录

* [examples/standard_demo.lean](examples/standard_demo.lean)（标准布局风格）
  经规范器转换后编译零错误，追加 8 项 `#eval` 与原文件输出逐字节一致；
* `do { }` / `by' { }` / `struct' { }` 等免布局性质经编译器探针实测
  （错列缩进、行首分号、注释穿插均通过）。
