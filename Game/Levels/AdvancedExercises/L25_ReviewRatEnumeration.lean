import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 25
Title "有理数の列挙の存在"

Introduction "列挙には重複があっても構いません。必要なのはすべての有理数が現れることです。"

/-- 有理数の列挙の存在。 -/
Statement : ∃ e : ℕ → ℚ, Function.Surjective e := by
  Hint "第19ワールドで証明した可算性と列挙の同値を使います。"
  Hint (hidden := true) "入力例：`exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable`。変数名は画面に合わせてください。"
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable

NewTheorem TextII.lineToPlaneInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 第19ワールドで証明した可算性と列挙の同値を使います。 Lean：`exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable`"
