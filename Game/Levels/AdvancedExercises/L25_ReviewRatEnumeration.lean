import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 25
Title "有理数の列挙の存在"

Introduction "
有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

列挙には重複があっても構いません。必要なのはすべての有理数が現れることです。
"

/-- 有理数の列挙の存在。 -/
Statement : ∃ e : ℕ → ℚ, Function.Surjective e := by
  Hint (strict := true) "第19ワールドで証明した可算性と列挙の同値を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable`"
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable

NewTheorem TextII.lineToPlaneInj

Conclusion "
### 証明を振り返る
有理数は空でない可算集合なので、自然数からの全射で列挙できます。同じ有理数が何度も現れても、後の比較には支障がありません。
"
