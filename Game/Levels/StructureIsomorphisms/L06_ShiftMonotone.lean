import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 6
Title "同じ全単射は順序を保つ"

Introduction "
全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

式を整理して `x + 1 ≤ y + 1` という形で考えてみましょう。
"

/-- 同じ全単射は順序を保つ。 -/
Statement : Monotone TextII.shiftEquiv := by
  Hint (strict := true) "大小関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y hxy`"
  intro x y hxy
  Hint (strict := true) "1を足す写像の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} + 1 ≤ {y} + 1`"
  change x + 1 ≤ y + 1
  Hint (strict := true) "両辺に同じ数を足しても順序は保たれます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.shiftNotAdd

Conclusion "
### 証明を振り返る
x ≤ y の両辺に同じ 1 を足しても大小は変わりません。この平行移動は全単射であることに加えて順序も保ちます。
"
