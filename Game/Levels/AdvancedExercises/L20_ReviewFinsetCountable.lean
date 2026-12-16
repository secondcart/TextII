import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 20
Title "可算型の有限集合全体は可算"

Introduction "有限列と有限集合では重複や順番の扱いが違います。"

/-- 可算型の有限集合全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (Finset α) := by
  Hint "有限列の可算性を型クラスとして利用します。"
  Hint (hidden := true) "入力例：`letI : Countable (List α) := TextII.reviewListCountable α`。変数名は画面に合わせてください。"
  letI : Countable (List α) := TextII.reviewListCountable α
  Hint "可算型からの全射によって終域の可算性を得ます。"
  Hint (hidden := true) "入力例：`exact (TextII.listToFiniteSetSurj α).countable`。変数名は画面に合わせてください。"
  exact (TextII.listToFiniteSetSurj α).countable

NewTheorem TextII.reviewListCountable

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 有限列の可算性を型クラスとして利用します。 Lean：`letI : Countable (List α) := TextII.reviewListCountable α`\n2. 得られた証明を現在の結論に適用する。 可算型からの全射によって終域の可算性を得ます。 Lean：`exact (TextII.listToFiniteSetSurj α).countable`"
