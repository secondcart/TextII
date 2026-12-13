import Game.Topics.SetOperations

World "SetOperations"
Level 4
Title "共通部分への所属"

Introduction "共通部分への所属には両方の所属条件が必要です。"

/-- 共通部分への所属。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (x : α) (ha : x ∈ A) (hb : x ∈ B) : x ∈ A ∩ B := by
  Hint "`change {x} ∈ A ∧ {x} ∈ B` と展開します。"
  change x ∈ A ∧ x ∈ B
  Hint "`constructor` で二つの目標を作ります。"
  constructor
  Hint "`exact {ha}` で A への所属を示します。"
  exact ha
  Hint "`exact {hb}` で B への所属を示します。"
  exact hb

Conclusion "連言の証明と同じです。別解は `exact ⟨ha, hb⟩` です。"
