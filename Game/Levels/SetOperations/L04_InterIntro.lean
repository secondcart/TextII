import Game.Topics.SetOperations

World "SetOperations"
Level 4
Title "共通部分への所属"

Introduction "
共通部分への所属には両方の所属条件が必要です。

式を整理して `x ∈ A ∧ x ∈ B` という形で考えてみましょう。
"

/-- 共通部分への所属。 -/
Statement {α : Type*} (A B : Set α) (x : α) (ha : x ∈ A) (hb : x ∈ B) : x ∈ A ∩ B := by
  Hint (strict := true) "共通部分に入るための二条件を「かつ」で書き下しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} ∈ {A} ∧ {x} ∈ {B}`"
  change x ∈ A ∧ x ∈ B
  Hint (strict := true) "A に入る証明と B に入る証明を、この順に一組にすれば両方を満たせます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{ha}, {hb}⟩`"
  exact ⟨ha, hb⟩

Conclusion "
### 証明を振り返る
x が A に属する証明と B に属する証明がそろうと、両方に属する証明を組にできます。順序は共通部分の左右に対応します。
"
