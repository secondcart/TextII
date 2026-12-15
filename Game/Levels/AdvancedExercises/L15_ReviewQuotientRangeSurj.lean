import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 15
Title "全射条件を使って商型から像への全射を再構成"

Introduction "像の元には定義によって原像が存在します。"

/-- 全射条件を使って商型から像への全射を再構成。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  Hint "誘導写像の全射条件を適用します。"
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  Hint "像を終域にした写像は全射です。"
  exact TextII.toRangeSurjective f

NewTheorem TextII.reviewQuotientRangeInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
