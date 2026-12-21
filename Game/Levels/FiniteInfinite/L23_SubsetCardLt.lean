import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 23
Title "真部分集合の要素数は真に小さい"

Introduction "
第21問の不等号から等号の場合を除くには、第22問で分かったことをどう使えばよいでしょうか。包含写像の二つの性質を組み合わせます。
"

/-- 真部分集合の要素数は真に小さい。 -/
Statement {α : Type*} [Fintype α] (S : Set α) [Fintype S] (hS : S ≠ Set.univ) : Fintype.card S < Fintype.card α := by
  Hint "包含写像について、単射性と全射でないことを示せば十分です。"
  Hint (hidden := true) "入力例　`apply Fintype.card_lt_of_injective_not_surjective (TextII.inclusion {S})`"
  apply Fintype.card_lt_of_injective_not_surjective (TextII.inclusion S)
  Hint "部分集合の元は、その値で区別できます。"
  Hint (hidden := true) "入力例　`exact TextII.inclusionInjective {S}`"
  exact TextII.inclusionInjective S
  Hint "全体集合と異なるという仮定で、全射の可能性を除きます。"
  Hint (hidden := true) "入力例　`exact TextII.inclusionNotSurj {S} {hS}`"
  exact TextII.inclusionNotSurj S hS

NewTheorem TextII.inclusionNotSurj Fintype.card_lt_of_injective_not_surjective

Conclusion "
### 証明を振り返る
有限集合の真部分集合からの包含写像は単射ですが、取りこぼす元があります。したがって真部分集合の要素数は厳密に小さくなります。
"
