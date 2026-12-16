import Game.Topics.SetOperations

World "SetOperations"
Level 3
Title "和集合への所属"

Introduction "
A に属することから和集合への所属を示します。B に属さないことを示す必要はありません。

式を整理して `x ∈ A ∨ x ∈ B` という形で考えてみましょう。
"

/-- 和集合への所属。 -/
Statement {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ A ∪ B := by
  Hint (strict := true) "和集合への所属を、二つの所属の「または」に読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} ∈ {A} ∨ {x} ∈ {B}`"
  change x ∈ A ∨ x ∈ B
  Hint (strict := true) "A に属することはすでに分かっているので、選言の左を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "仮定で与えられた A への所属を使います。B への所属を調べる必要はありません。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 証明を振り返る
x が A に属する時点で、和集合の二つの入口のうち一つが使えます。B に入るかどうかで場合を分ける必要はありません。
"
