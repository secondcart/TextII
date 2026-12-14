import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 27
Title "命題17.6：有限集合は真部分集合と全単射にならない"

Introduction "全単射があると仮定すると要素数が等しくなり、真部分集合の狭義不等式と矛盾します。"

/-- 命題17.6：有限集合は真部分集合と全単射にならない。 -/
Statement {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  Hint "全単射が存在すると仮定します。"
  intro h
  Hint "全単射 e を取り出します。"
  rcases h with ⟨e⟩
  Hint "α の列挙データを局所的に構成します。"
  letI : Fintype α := Fintype.ofFinite α
  Hint "S の有限性を登録します。"
  letI : Finite S := TextII.subsetFinite S
  Hint "S の列挙データを構成します。"
  letI : Fintype S := Fintype.ofFinite S
  Hint "真部分集合の狭義不等式を得ます。"
  have hlt := TextII.subsetCardLt S hS
  Hint "全単射による要素数の等号を得ます。"
  have heq := Fintype.card_congr e
  Hint "狭義不等式と等号は矛盾します。"
  omega

NewTheorem TextII.rangeFinite

Conclusion "有限集合と真部分集合は同じ大きさになりません。"
