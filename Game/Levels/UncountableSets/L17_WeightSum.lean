import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 17
Title "重みの無限和は 1"

Introduction "
すべての位置で重みを使い切ったとき、総和はどれだけになりますか。

`∑'` は無限和を表します。第12問で収束が分かった重みの級数に、初項と公比から和を求める公式を使います。
"

/-- 重みの無限和は 1。 -/
Statement : (∑' n : ℕ, TextII.weight n) = 1 := by
  Hint "式を開いて初項と公比を読み取ります。"
  Hint (hidden := true) "入力例　`unfold TextII.weight`"
  unfold TextII.weight
  Hint "初項 2/3、公比 1/3 として等比級数の和の公式を適用します。"
  Hint (hidden := true) "入力例　`rw [TextII.geometricTotal (2 / 3) (r := 1 / 3) (by norm_num) (by norm_num)]`"
  rw [TextII.geometricTotal (2 / 3) (r := 1 / 3) (by norm_num) (by norm_num)]
  Hint "分子と分母がともに 2/3 なので商が求まります。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition tsum
NewTheorem TextII.geometricTotal Summable.of_nonneg_of_le

Conclusion "
### 紙の証明
初項を「1 から公比を引いた数」で割ると、`(2 / 3) / (1 - 1 / 3) = 1` です。すべての成分が `true` の列なら、この値を実際に取ります。
"
