import Brace

-- 纯花括号方言演示：全文件零布局敏感语法（缩进随意、注释任意穿插）
-- 编译（仓库根目录下）：先 lean -o Brace.olean Brace.lean，再 LEAN_PATH=. lean examples/dialect_demo.lean

block' {
  -- ── 结构体 ──
  structure' Point where { x : Nat
    -- 字段间注释
    ; y : Nat; };

  -- ── namespace / mutual / match / fun ──
  namespace' Geometry {
    def origin : Point := struct' { x := 0
      ; y := 0; };
    def shift (p : Point) (dx dy : Nat) : Point := struct' { x := p.x + dx
      ; y := p.y + dy; };
  };

  mutual' {
    def isEven : Nat → Bool := fun' { 0 => true
      ; n + 1 => isOdd n; };
    def isOdd : Nat → Bool := fun' { 0 => false
      ; n + 1 => isEven n; };
  };

  def describe (n : Nat) : String := match' n with { 0 => "zero"
    ; 1 => "one"
    ; _ => "many"; };

  def pred : Nat → Nat := fun' { 0 => 0
    ; n + 1 => n; };

  -- ── do 块：原生花括号（withoutPosition，真正免布局） ──
  def demo : IO Unit := do {
    let mut x := 1;
    x := x + 1;
    IO.println s!"x = {x}";
    -- if / for 分支也是花括号
    if x > 1 then { IO.println "big"; } else { IO.println "small"; };
    for i in [0, 1, 2] do {
      IO.println i;
    };
  };

  -- ── by 块：方言 by'（原生 by 花括号内有列检查） ──
  def four : Nat := by' {
    have h : 2 + 2 = 4 := by' { rfl };
    exact 2 + 2;
  };

  #eval demo;
  #eval describe 0;
  #eval describe 42;
  #eval isEven 4;
  #eval pred 7;
  #eval four;
  #eval Geometry.shift Geometry.origin 3 4;
}
