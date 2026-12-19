import Game.Topics.SetOperations

World "SetOperations"
Level 3
Title "和集合への所属"

Introduction "
第1問の和集合の定義を具体的な所属の証明に使います。x は A に属していますが、B に入るかどうかはまだ分かっていません。これだけで和集合に入れるでしょうか。
"

/-- 和集合への所属。 -/
Statement {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ A ∪ B := by
  Hint "和集合への所属を、二つの所属の「または」に読み替えます。"
  Hint (hidden := true) "入力例　`change {x} ∈ {A} ∨ {x} ∈ {B}`"
  change x ∈ A ∨ x ∈ B
  Hint "A に属することはすでに分かっているので、選言の左を選びます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "仮定で与えられた A への所属を使います。B への所属を調べる必要はありません。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 証明を振り返る
x が A に属する時点で、和集合の二つの入口のうち一つが使えます。B に入るかどうかで場合を分ける必要はありません。
"
