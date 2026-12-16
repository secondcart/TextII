import Game.Topics.SetOperations

World "SetOperations"
Level 5
Title "共通部分の所属を分解する"

Introduction "
今度は共通部分への所属が仮定にあります。連言の分解を思い出しましょう。

ここで示すのは `x ∈ A` です。
"

/-- 共通部分の所属を分解する。 -/
Statement {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A ∩ B) : x ∈ A := by
  Hint (strict := true) "共通部分への所属が仮定にあるので、それを二つの所属の連言に直します。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} ∈ {A} ∧ {x} ∈ {B} at {hx}`"
  change x ∈ A ∧ x ∈ B at hx
  Hint (strict := true) "A への所属と B への所属を別々に使えるようにしましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with ⟨ha, hb⟩`"
  rcases hx with ⟨ha, hb⟩
  Hint (strict := true) "今回の結論は A への所属なので、取り出した左側を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha

Conclusion "
### 証明を振り返る
共通部分への所属から一方の集合への所属を得るときには、組になった証明の片方だけを選べます。同じ理由で B への所属も得られます。
"
