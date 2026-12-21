import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 21
Title "部分集合と全体の要素数を比べる"

Introduction "
第20問では有限性だけを確かめました。`[Fintype α]` と `[Fintype S]` があって両方を数えられるとき、包含写像からどの向きの不等式が得られますか。
"

/-- 部分集合と全体の要素数を比べる。 -/
Statement {α : Type*} [Fintype α] (S : Set α) [Fintype S] : Fintype.card S ≤ Fintype.card α := by
  Hint "包含写像の単射性から要素数を比較します。"
  Hint (hidden := true) "入力例　`exact Fintype.card_le_of_injective (TextII.inclusion {S}) (TextII.inclusionInjective {S})`"
  exact Fintype.card_le_of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

NewTheorem TextII.subsetFinite Fintype.card_le_of_injective

Conclusion "
### 証明を振り返る
部分集合の元は、包含写像で元の集合の異なる元に対応します。有限の場合、この単射から要素数の不等式が従います。
"
