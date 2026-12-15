import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 25
Title "有理数の列挙の存在"

Introduction "列挙には重複があっても構いません。必要なのはすべての有理数が現れることです。"

/-- 有理数の列挙の存在。 -/
Statement : ∃ e : ℕ → ℚ, Function.Surjective e := by
  Hint "第19ワールドで証明した可算性と列挙の同値を使います。"
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable

NewTheorem TextII.lineToPlaneInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
