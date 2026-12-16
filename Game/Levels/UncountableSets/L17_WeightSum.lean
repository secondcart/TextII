import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 17
Title "重みの無限和は1"

Introduction "重みの無限和は1。\n\nこの問題の最初の方針：定義上等しい具体的な式に読み替える。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 重みの無限和は1。 -/
Statement : (∑' n : ℕ, TextII.weight n) = 1 := by
  Hint "重みの定義を無限和の中で展開します。"
  Hint (hidden := true) "入力例：`change (∑' n : ℕ, (2 / 3 : ℝ) * (1 / 3 : ℝ)^n) = 1`。変数名は画面に合わせてください。"
  change (∑' n : ℕ, (2 / 3 : ℝ) * (1 / 3 : ℝ)^n) = 1
  Hint "定数2/3を無限和の外に出します。"
  Hint (hidden := true) "入力例：`rw [Summable.tsum_mul_left (2 / 3 : ℝ) TextII.geoSummable]`。変数名は画面に合わせてください。"
  rw [Summable.tsum_mul_left (2 / 3 : ℝ) TextII.geoSummable]
  Hint "公比1/3の幾何級数の和の公式で書き換えます。"
  Hint (hidden := true) "入力例：`rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]`。変数名は画面に合わせてください。"
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  Hint "残った数値の計算を行います。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition tsum
NewTheorem tsum_geometric_of_lt_one Summable.tsum_mul_left

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 重みの定義を無限和の中で展開します。 Lean：`change (∑' n : ℕ, (2 / 3 : ℝ) * (1 / 3 : ℝ)^n) = 1`\n2. 等式または同値を用いて書き換える。 定数2/3を無限和の外に出します。 Lean：`rw [Summable.tsum_mul_left (2 / 3 : ℝ) TextII.geoSummable]`\n3. 等式または同値を用いて書き換える。 公比1/3の幾何級数の和の公式で書き換えます。 Lean：`rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]`\n4. 具体的な数値を計算する。 残った数値の計算を行います。 Lean：`norm_num`"
