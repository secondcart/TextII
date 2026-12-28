import Game.Topics.Sets

World "Sets"
Level 11
Title "双方向の包含から等号を得る"

Introduction "
第10問の同値のうち、両向きの包含から等号を導く向きだけを使うときは、どの仮定を渡せばよいでしょうか。Mathlib の `Set.Subset.antisymm` で確かめます。
"

/-- 双方向の包含から等号を得る。 -/
Statement {α : Type*} (A B : Set α) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  Hint "二集合が互いに相手に含まれています。包含の反対称性に二つの仮定を順に渡せます。"
  Hint (hidden := true) "入力例　`exact Set.Subset.antisymm {hAB} {hBA}`"
  exact Set.Subset.antisymm hAB hBA

NewTheorem Set.Subset.antisymm TextII.eqIffSubsetBoth

Conclusion "
### 証明を振り返る
一方の集合にしか属さない元は、二つの包含のどちらかに反します。両方向の包含があるとき、二集合の所属条件は一致します。
"
