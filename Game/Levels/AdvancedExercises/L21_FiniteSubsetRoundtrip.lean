import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 21
Title "Finset に変えてから元の部分集合に戻す"

Introduction "
`Set α` の元に有限性の証明を添えたものを `Finset α` に変えると、所属する元は変わるでしょうか。

`TextII.FiniteSubsets α` の元 `S` は集合 `S.val` と証明 `S.property` の組です。`TextII.finiteSubsetToFinset` はその証明を使って有限集合を作ります。
"

/-- Finset に変えてから元の部分集合に戻す。 -/
Statement {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  Hint "`Set.Finite.coe_toFinset` には、`{S}` のどの成分を渡せばよいでしょうか。"
  Hint (hidden := true) "入力例　`exact Set.Finite.coe_toFinset {S}.property`"
  exact Set.Finite.coe_toFinset S.property

NewDefinition TextII.FiniteSubsets TextII.finiteSubsetToFinset
NewTheorem TextII.reviewFinsetCountable Set.Finite.coe_toFinset

Conclusion "
### 証明を振り返る
`S.property.toFinset` を集合として読むと `S.val` が戻ります。有限であることの証明を使って表し方を変えても、所属条件は同じです。
"
