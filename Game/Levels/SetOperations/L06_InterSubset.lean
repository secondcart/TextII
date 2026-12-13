import Game.Topics.SetOperations

World "SetOperations"
Level 6
Title "共通部分は元の集合の部分集合"

Introduction "包含の定義は、左の任意の元が右にも属することです。"

/-- 共通部分は元の集合の部分集合。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  Hint "`intro x hx` で共通部分の任意の元を取ります。"
  intro x hx
  Hint "`rcases {hx} with ⟨ha, hb⟩` で所属を分解します。"
  rcases hx with ⟨ha, hb⟩
  Hint "`exact {ha}` で A への所属を示します。"
  exact ha

Conclusion "共通部分の元は必ず A の元でもあります。"
