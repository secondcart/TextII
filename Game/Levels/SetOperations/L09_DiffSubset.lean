import Game.Topics.SetOperations

World "SetOperations"
Level 9
Title "差集合は元の集合の部分集合"

Introduction "B に属さない条件を取り出しても、今回の目標には使う必要がありません。"

/-- 差集合は元の集合の部分集合。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : A \ B ⊆ A := by
  Hint "`intro x hx` で差集合の元を取ります。"
  intro x hx
  Hint "`rcases {hx} with ⟨ha, hnb⟩` で所属・非所属を取り出します。"
  rcases hx with ⟨ha, hnb⟩
  Hint "`exact {ha}` で A への所属を示します。"
  exact ha

Conclusion "差集合の任意の元は A に属します。"
