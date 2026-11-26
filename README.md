# BraceLean — Brace-style Dialect Toolkit for Lean 4

> 中文版本：[README.zh-CN.md](README.zh-CN.md)

Rewrite Lean 4's layout-sensitive syntax (structure carried by indentation) in an
explicit brace + semicolon style. Two tools:

| Tool | File | Purpose |
|---|---|---|
| **Adapter** | [Brace.lean](Brace.lean) | Reusable module: `import Brace`, then write the brace dialect directly |
| **One-shot normalizer** | [bracenorm.lean](bracenorm.lean) | Automatically converts a layout-style `.lean` file to the brace dialect |

Requirements: Lean 4.36.0 (other versions untested).

## Adapter usage

```sh
lean -o Brace.olean Brace.lean      # build the .olean once
lean your_file.lean                 # make sure LEAN_PATH points at this directory (containing Brace.olean)
```

Then `import Brace` in your file to use:

| Dialect syntax | Layout-sensitive form it replaces |
|---|---|
| `block' { c1; c2; ... }` | top-level command sequence |
| `namespace' N { ... }` / `section' [N] { ... }` | `namespace ... end` |
| `mutual' { ... }` | `mutual ... end` |
| `match' e with { p => e; ... }` | `match ... with \| ...` |
| `fun' { p => e; ... }` | `fun \| ...` |
| `by' { t1; t2; ... }` | `by` tactic block |
| `struct' { x := v; ... }` | struct instance `{ x := v, ... }` |
| `structure' S where { x : T; ... }` | `structure` fields |

Natively layout-free, use as-is: `do { ...; ... }`, `let x := e; ...`,
`if c then { ... } else { ... }`, `for ... do { ... }`, inductive `|` alternatives.

Notes:

- All dialect syntax is parsed with `sepBy` separators or turned into ASTs by
  macros, so it is **completely indentation-independent**;
- items inside `do { }` **must be separated by `;`** (otherwise adjacent items
  merge into a single application);
- `do` items and brace branches are natively layout-free (`withoutPosition`), but
  `by { }` and struct literals `{ }` still enforce column checks (each element's
  column ≥ first element's column) — use `by'` / `struct'` for multi-line or
  misindented code;
- struct literals use commas while the dialect `struct'` uses semicolons — the
  opposite of the `where` sugar convention; don't mix them up.

A hand-written example lives in [examples/dialect_demo.lean](examples/dialect_demo.lean)
(arbitrary indentation, comments anywhere; all 7 `#eval`s produce correct results).

## One-shot normalizer usage

```sh
lean --run bracenorm.lean <input.lean> [output.lean]
# default output: <input>.braced.lean
```

Algorithm: parse the whole file into a syntax tree → **insertion-only text
rewriting** (insert `{ }`/`;` at token boundaries, replace a handful of keyword
tokens such as `where`/`|`/`end`) → original text and comments preserved byte
for byte. No token's column is ever moved, and explicit separators only relax
parsing constraints, so the conversion is **semantics-preserving**.

Conversion table:

* top-level command sequence → `block' { c1; c2; ... }`
* `namespace N ... end` → `namespace' N { ... }` (same for `section`)
* `mutual ... end` → `mutual' { ... }`
* `do` layout blocks → native `do { ...; ... }`
* `by` tactic blocks → `by' { ...; ... }`
* `match`/`fun` alternatives → `match'`/`fun'`
* `where` struct instances → `struct' { x := v; ... }`
* `structure` fields → `structure' S where { x : T; ... }`
* equation definitions `def f : T | p => e` → `def f : T := fun' { p => e }`
* `let`/`have` layout chains → semicolon form

The output file is self-contained (the dialect preamble is inlined; only
`import Lean` is needed) and compiles directly with `lean output.lean`.

Constructs that cannot be safely converted produce a warning and are kept as-is
(still layout-sensitive): letRec/`where` clauses, computedField, `structure`
with `extends`/`deriving`/default values, alternatives with or-patterns,
`match h : e` discriminants. The input file's own imports (including third-party
notation) are supported: the parser environment is built from the header imports.

## Verification

* [examples/standard_demo.lean](examples/standard_demo.lean) (standard layout
  style) converts with the normalizer and compiles with zero errors; 8 appended
  `#eval`s produce byte-identical output to the original file;
* the layout-free properties of `do { }` / `by' { }` / `struct' { }` were verified
  with compiler probes (misindented columns, semicolons at line starts,
  interleaved comments all pass).
