import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 21
Title "部分集合の要素数は元の集合以下"

Introduction "Fintype α と Fintype S は両方の列挙データです。"

/-- 部分集合の要素数は元の集合以下。 -/
Statement {α : Type*} [Fintype α] (S : Set α) [Fintype S] : Fintype.card S ≤ Fintype.card α := by
  Hint "包含写像の単射性から要素数を比較します。"
  exact Fintype.card_le_of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

NewTheorem TextII.subsetFinite Fintype.card_le_of_injective

Conclusion "部分集合の要素数は増えません。"
