import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 17
Title "重みの無限和は1"

Introduction "重みの無限和は1。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 重みの無限和は1。 -/
Statement : (∑' n : ℕ, TextII.weight n) = 1 := by
  Hint "重みの定義を無限和の中で展開します。"
  change (∑' n : ℕ, (2 / 3 : ℝ) * (1 / 3 : ℝ)^n) = 1
  Hint "定数2/3を無限和の外に出します。"
  rw [Summable.tsum_mul_left (2 / 3 : ℝ) TextII.geoSummable]
  Hint "公比1/3の幾何級数の和の公式で書き換えます。"
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  Hint "残った数値の計算を行います。"
  norm_num

NewDefinition tsum
NewTheorem tsum_geometric_of_lt_one Summable.tsum_mul_left

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
