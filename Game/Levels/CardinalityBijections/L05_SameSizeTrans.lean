import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 5
Title "命題18.2：推移性"

Introduction "二つの全単射を合成すると全単射です。e.trans d は d を e の後に適用します。"

/-- 命題18.2：推移性。 -/
Statement {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  Hint "α から β への全単射を取り出します。"
  rcases hab with ⟨e⟩
  Hint "β から γ への全単射を取り出します。"
  rcases hbc with ⟨d⟩
  Hint "合成した全単射を選びます。"
  exact ⟨e.trans d⟩

NewTheorem TextII.sameSizeSymm

Conclusion "ここで証明した内容を次の問題でも利用します。"
