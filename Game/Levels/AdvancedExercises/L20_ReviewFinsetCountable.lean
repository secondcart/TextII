import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 20
Title "可算型の有限集合全体は可算"

Introduction "有限列と有限集合では重複や順番の扱いが違います。"

/-- 可算型の有限集合全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (Finset α) := by
  Hint "有限列の可算性を型クラスとして利用します。"
  letI : Countable (List α) := TextII.reviewListCountable α
  Hint "可算型からの全射によって終域の可算性を得ます。"
  exact (TextII.listToFiniteSetSurj α).countable

NewTheorem TextII.reviewListCountable

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
