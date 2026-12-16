import Game.Topics.Quantifiers

World "Quantifiers"
Level 5
Title "一意存在：2倍すると6になる実数"

Introduction "
∃! は条件を満たす対象がただ一つ存在するという意味です。候補3の存在性と、任意の解が3に等しいという一意性を示します。
"

/-- 一意存在：2倍すると6になる実数。 -/
Statement : ∃! x : ℝ, 2 * x = 6 := by
  Hint (strict := true) "2 倍して 6 になる候補を一つ決めます。候補が解であることと、ほかに解がないことが残ります。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨3, ?_, ?_⟩`"
  refine ⟨3, ?_, ?_⟩
  Hint (strict := true) "選んだ 3 を代入して等式を確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "一意性のため、同じ等式を満たす別の候補を任意に取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "その候補の 2 倍が 6 です。両辺を 2 で割れば、候補は 3 に決まります。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewDefinition ExistsUnique

Conclusion "
### 証明を振り返る
3 を二倍すると 6 なので解は実際にあります。どの解 y も 2y = 6 の両辺を 2 で割れば y = 3 です。存在と一意性は別々の主張です。
"
