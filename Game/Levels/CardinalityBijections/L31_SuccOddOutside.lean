import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 31
Title "自然数の例：奇数は A* の外側"

Introduction "0始まりでは奇数は A* に属しません。"

/-- 自然数の例：奇数は A* の外側。 -/
Statement (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  Hint "奇数が A* に属すると仮定します。"
  intro h
  Hint "偶数である証人を取り出します。"
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  Hint "奇数と偶数の等号は矛盾します。"
  omega

NewTheorem TextII.succStarEven

Conclusion "外側の計算規則を適用する準備ができました。"
