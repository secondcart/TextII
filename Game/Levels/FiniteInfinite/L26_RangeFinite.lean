import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 26
Title "命題17.5：有限集合の像は有限"

Introduction "終域 β は無限でも構いません。"

/-- 命題17.5：有限集合の像は有限。 -/
Statement {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  Hint "像への全射を使い、有限性を移します。"
  Hint (hidden := true) "入力例：`exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)`。変数名は画面に合わせてください。"
  exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)

NewTheorem TextII.toRangeSurjective Finite.of_surjective

Conclusion "有限個の入力から得られる出力は有限個です。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 像への全射を使い、有限性を移します。 Lean：`exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)`"
