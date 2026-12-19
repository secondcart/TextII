import Game.Topics.SetOperations

World "SetOperations"
Level 5
Title "共通部分の所属を分解する"

Introduction "
第4問では二つの所属の証明を組にしました。今度は共通部分への所属から、その組を取り出します。
"

/-- 共通部分の所属を分解する。 -/
Statement {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A ∩ B) : x ∈ A := by
  Hint "共通部分への所属が仮定にあるので、それを二つの所属の連言に直します。"
  Hint (hidden := true) "入力例　`change {x} ∈ {A} ∧ {x} ∈ {B} at {hx}`"
  change x ∈ A ∧ x ∈ B at hx
  Hint "A への所属と B への所属を別々に使えるようにしましょう。"
  Hint (hidden := true) "入力例　`rcases {hx} with ⟨ha, hb⟩`"
  rcases hx with ⟨ha, hb⟩
  Hint "今回の結論は A への所属なので、取り出した左側を使います。"
  Hint (hidden := true) "入力例　`exact {ha}`"
  exact ha

Conclusion "
### 証明を振り返る
共通部分への所属から一方の集合への所属を得るときには、組になった証明の片方だけを選べます。同じ理由で B への所属も得られます。
"
