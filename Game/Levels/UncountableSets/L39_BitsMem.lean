import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 39
Title "1の位置を部分集合にする"

Introduction "
二値列で true になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。
"

/-- 1の位置を部分集合にする。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  Hint (strict := true) "bitsToSet の定義を読むだけで同値が成立します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.bitsToSet

Conclusion "
### 証明を振り返る
二値列から true の位置だけを記録すれば、自然数の部分集合ができます。記録されなかった位置の値は false と分かります。
"
