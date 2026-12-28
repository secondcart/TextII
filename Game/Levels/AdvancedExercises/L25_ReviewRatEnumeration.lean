import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 25
Title "有理数の列挙の存在"

Introduction "
平面から直線へ向かうために、一つの実数をたくさんの有理数と比べます。すべての有理数に順に出会える列はあるでしょうか。

第19回第36問で、空でない型について可算性と列挙の存在を結び付けました。
"

/-- 有理数の列挙の存在。 -/
Statement : ∃ e : ℕ → ℚ, Function.Surjective e := by
  Hint "第19回第43問の `TextII.rationalsCountable` を、可算性から列挙を得る向きに使いましょう。"
  Hint (hidden := true) "入力例　`exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable`"
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable

NewTheorem TextII.lineToPlaneInj

Conclusion "
### 証明を振り返る
有理数全体は空でなく可算なので、自然数から有理数への全射が存在します。ここで必要なのは全射の存在です。具体的にどの列を使うかは次で決めます。
"
