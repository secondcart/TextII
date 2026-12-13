import Game.Topics.SetOperations

World "SetOperations"
Level 3
Title "和集合への所属"

Introduction "A に属することから和集合への所属を示します。B に属さないことを示す必要はありません。"

/-- 和集合への所属。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ A ∪ B := by
  Hint "`change {x} ∈ A ∨ {x} ∈ B` で所属条件を展開します。"
  change x ∈ A ∨ x ∈ B
  Hint "`left` で選言の左側を示します。"
  left
  Hint "`exact {hx}` で仮定を使います。"
  exact hx

Conclusion "和集合への所属は、選言の一方を示せば十分です。"
