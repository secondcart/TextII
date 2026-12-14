import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 4
Title "命題18.2：対称性"

Introduction "全単射の逆写像も全単射です。"

/-- 命題18.2：対称性。 -/
Statement {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  Hint "全単射 e を取り出します。"
  rcases h with ⟨e⟩
  Hint "逆向きの全単射を証人として選びます。"
  exact ⟨e.symm⟩

NewTheorem TextII.sameSizeRefl

Conclusion "ここで証明した内容を次の問題でも利用します。"
