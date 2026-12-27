import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 6
Title "同じ全単射は順序を保つ"

Introduction "
加法を保たなかった第5問の写像は、二数の大小関係も変えてしまうでしょうか。

`Monotone f` は `x ≤ y` なら `f x ≤ f y` という条件です。
"

/-- 同じ全単射は順序を保つ。 -/
Statement : Monotone TextII.shiftEquiv := by
  Hint "比較する二数と、移す前の不等式を受け取りましょう。"
  Hint (hidden := true) "入力例　`intro x y hxy`"
  intro x y hxy
  Hint "移した後の二数を、それぞれ元の整数を使って表します。"
  Hint (hidden := true) "入力例　`change {x} + 1 ≤ {y} + 1`"
  change x + 1 ≤ y + 1
  Hint "両辺に同じ数を足したときの不等式を確かめましょう。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.shiftNotAdd

Conclusion "
### 証明を振り返る
すべての点を同じだけ動かすので、左右の順は保たれます。このように元の比較から像の比較が従うことを、順序の保存といいます。
"
