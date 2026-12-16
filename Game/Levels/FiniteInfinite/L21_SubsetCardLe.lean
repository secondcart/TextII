import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 21
Title "部分集合の要素数は元の集合以下"

Introduction "
S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

Fintype α と Fintype S は両方の列挙データです。
"

/-- 部分集合の要素数は元の集合以下。 -/
Statement {α : Type*} [Fintype α] (S : Set α) [Fintype S] : Fintype.card S ≤ Fintype.card α := by
  Hint (strict := true) "包含写像の単射性から要素数を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Fintype.card_le_of_injective (TextII.inclusion {S}) (TextII.inclusionInjective {S})`"
  exact Fintype.card_le_of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

NewTheorem TextII.subsetFinite Fintype.card_le_of_injective

Conclusion "
### 証明を振り返る
部分集合の元は、包含写像で元の集合の異なる元に対応します。有限の場合、この単射から要素数の不等式が従います。
"
