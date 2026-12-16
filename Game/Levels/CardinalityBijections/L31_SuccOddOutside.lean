import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 31
Title "自然数の例：奇数は A* の外側"

Introduction "
f と g にどちらも後者写像を使うと、一往復で番号は 2 増えます。最初に届かない点から何が生成されるか調べます。

0始まりでは奇数は A* に属しません。
"

/-- 自然数の例：奇数は A* の外側。 -/
Statement (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  Hint (strict := true) "奇数が A* に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "偶数である証人を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.succStarEven (2 * {n} + 1)).mp {h} with ⟨k, hk⟩`"
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  Hint (strict := true) "奇数と偶数の等号は矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.succStarEven

Conclusion "
### 証明を振り返る
2n + 1 はどの自然数の 2 倍にもなりません。A* の元はすべて偶数なので、奇数は必ず外側の枝に進みます。
"
