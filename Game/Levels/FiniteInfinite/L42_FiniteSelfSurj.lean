import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 42
Title "演習17.9：有限集合上の単射は全射"

Introduction "教科書の方針に従い、像が真部分集合だと仮定して命題17.6に矛盾させます。有限型一般で証明します。"

/-- 演習17.9：有限集合上の単射は全射。 -/
Statement {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  Hint "全射性を像が全体集合と等しいことに帰着します。"
  Hint (hidden := true) "入力例：`apply (TextII.surjIffRangeUniv f).mpr`。変数名は画面に合わせてください。"
  apply (TextII.surjIffRangeUniv f).mpr
  Hint "像が全体集合と等しくないと仮定します。"
  Hint (hidden := true) "入力例：`by_contra hn`。変数名は画面に合わせてください。"
  by_contra hn
  Hint "命題17.6により、像への全単射は存在しないはずです。"
  Hint (hidden := true) "入力例：`exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)`。変数名は画面に合わせてください。"
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)

NewTheorem TextII.toRangeEquiv

Conclusion "既存の Finite.surjective_of_injective に頼らず、命題17.6を用いて証明しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 全射性を像が全体集合と等しいことに帰着します。 Lean：`apply (TextII.surjIffRangeUniv f).mpr`\n2. 結論の否定を仮定して矛盾を導く。 像が全体集合と等しくないと仮定します。 Lean：`by_contra hn`\n3. 得られた証明を現在の結論に適用する。 命題17.6により、像への全単射は存在しないはずです。 Lean：`exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)`"
