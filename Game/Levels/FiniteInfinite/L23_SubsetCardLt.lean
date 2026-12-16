import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 23
Title "真部分集合の要素数は真に小さい"

Introduction "包含写像は単射かつ非全射です。"

/-- 真部分集合の要素数は真に小さい。 -/
Statement {α : Type*} [Fintype α] (S : Set α) [Fintype S] (hS : S ≠ Set.univ) : Fintype.card S < Fintype.card α := by
  Hint "単射かつ非全射の要素数比較の定理を適用します。"
  Hint (hidden := true) "入力例：`exact Fintype.card_lt_of_injective_not_surjective (TextII.inclusion S) (TextII.inclusionInjective S) (TextII.inclusionNotSurj S hS)`。変数名は画面に合わせてください。"
  exact Fintype.card_lt_of_injective_not_surjective (TextII.inclusion S) (TextII.inclusionInjective S) (TextII.inclusionNotSurj S hS)

NewTheorem TextII.inclusionNotSurj Fintype.card_lt_of_injective_not_surjective

Conclusion "命題17.6の要素数の狭義不等式を得ました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 単射かつ非全射の要素数比較の定理を適用します。 Lean：`exact Fintype.card_lt_of_injective_not_surjective (TextII.inclusion S) (TextII.inclusionInjective S) (TextII.inclusionNotSurj S hS)`"
