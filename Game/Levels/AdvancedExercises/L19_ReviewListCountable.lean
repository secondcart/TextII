import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 19
Title "可算型の有限列全体は可算"

Introduction "各長さに分ける可算和の議論を思い出しましょう。"

/-- 可算型の有限列全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (List α) := by
  Hint "有限列全体の可算性を表す既存の型クラスを利用します。"
  infer_instance

NewTheorem TextII.listToFiniteSetSurj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
