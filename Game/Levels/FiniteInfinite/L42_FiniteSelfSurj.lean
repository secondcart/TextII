import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 42
Title "演習17.9：有限集合上の単射は全射"

Introduction "教科書の方針に従い、像が真部分集合だと仮定して命題17.6に矛盾させます。有限型一般で証明します。"

/-- 演習17.9：有限集合上の単射は全射。 -/
Statement {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  Hint "全射性を像が全体集合と等しいことに帰着します。"
  apply (TextII.surjIffRangeUniv f).mpr
  Hint "像が全体集合と等しくないと仮定します。"
  by_contra hn
  Hint "命題17.6により、像への全単射は存在しないはずです。"
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)

NewTheorem TextII.toRangeEquiv

Conclusion "既存の Finite.surjective_of_injective に頼らず、命題17.6を用いて証明しました。"
