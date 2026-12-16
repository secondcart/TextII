import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 11
Title "幾何級数の収束"

Introduction "
公比が 1/3 の等比級数を考えます。`Summable` は級数が総和可能であることを表します。公比が 0 以上 1 未満なら収束するという定理を使えます。
"

/-- 幾何級数の収束。 -/
Statement : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  Hint (strict := true) "各項は同じ数 1/3 の自然数乗です。等比級数の収束条件に帰着させます。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.geometricConverges`"
  apply TextII.geometricConverges
  Hint (strict := true) "まず公比は正なので 0 以上です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "次に 1/3 と 1 を比較します。分母を払えば 1 < 3 です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition Summable
NewTheorem TextII.geometricConverges

Conclusion "
### 紙の証明
公比 1/3 は 0 以上 1 未満です。したがって等比級数の収束定理から、初項 1、公比 1/3 の級数は収束します。
"
