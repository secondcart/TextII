import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 11
Title "幾何級数の収束"

Introduction "Summable は級数が総和可能であることを表します。無限和の記号を書くだけでは、収束は保証されません。"

/-- 幾何級数の収束。 -/
Statement : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  Hint "公比が0以上1未満であることを確認して幾何級数の定理を使います。"
  Hint (hidden := true) "入力例：`exact summable_geometric_of_lt_one (by norm_num) (by norm_num)`。変数名は画面に合わせてください。"
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

NewDefinition Summable
NewTheorem summable_geometric_of_lt_one

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 公比が0以上1未満であることを確認して幾何級数の定理を使います。 Lean：`exact summable_geometric_of_lt_one (by norm_num) (by norm_num)`"
