import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 17
Title "重みの無限和は1"

Introduction "
`∑'` は無限和を表します。初項 c、公比 r の等比級数の和は、0 ≤ r < 1 のとき c/(1−r) です。
"

/-- 重みの無限和は1。 -/
Statement : (∑' n : ℕ, TextII.weight n) = 1 := by
  Hint (strict := true) "式を開いて初項と公比を読み取ります。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.weight`"
  unfold TextII.weight
  Hint (strict := true) "初項 2/3、公比 1/3 として等比級数の和の公式を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.geometricTotal (2 / 3) (r := 1 / 3) (by norm_num) (by norm_num)]`"
  rw [TextII.geometricTotal (2 / 3) (r := 1 / 3) (by norm_num) (by norm_num)]
  Hint (strict := true) "分子と分母がともに 2/3 なので商が求まります。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition tsum
NewTheorem TextII.geometricTotal

Conclusion "
### 紙の証明
すべての重みを足すと、初項 2/3、公比 1/3 の等比級数の和になります。公比が 1 未満なので和の公式を使えて、(2/3)/(1−1/3) = 1 です。
"
