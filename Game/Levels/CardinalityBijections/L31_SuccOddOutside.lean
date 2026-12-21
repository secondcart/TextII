import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 31
Title "自然数の例：奇数は A* の外側"

Introduction "
第30問を奇数に適用すると、どんな等式が必要になりますか。後続写像の例で、外側の計算規則を使う準備をします。
"

/-- 自然数の例：奇数は A* の外側。 -/
Statement (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  Hint "奇数が `A*` に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "偶数である証人を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.succStarEven (2 * {n} + 1)).mp {h} with ⟨k, hk⟩`"
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  Hint "奇数と偶数の等号は矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.succStarEven

Conclusion "
### 証明を振り返る
奇数が `A*` に入れば `2 * n + 1 = 2 * k` となる自然数 k があるはずです。左辺と右辺は 2 で割った余りが異なるので、そのような k は存在しません。
"
