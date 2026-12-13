import Game.Topics.SetOperations

World "SetOperations"
Level 5
Title "共通部分の所属を分解する"

Introduction "今度は共通部分への所属が仮定にあります。連言の分解を思い出しましょう。"

/-- 共通部分の所属を分解する。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A ∩ B) : x ∈ A := by
  Hint "`change {x} ∈ A ∧ {x} ∈ B at {hx}` で仮定を展開します。"
  change x ∈ A ∧ x ∈ B at hx
  Hint "`rcases {hx} with ⟨ha, hb⟩` で二つの条件を取り出します。"
  rcases hx with ⟨ha, hb⟩
  Hint "`exact {ha}` を使います。"
  exact ha

Conclusion "ゴールにある連言は組み立て、仮定にある連言は分解します。"
