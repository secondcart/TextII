import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 31
Title "自然数の例：奇数は A* の外側"

Introduction "0始まりでは奇数は A* に属しません。"

/-- 自然数の例：奇数は A* の外側。 -/
Statement (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  Hint "奇数が A* に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "偶数である証人を取り出します。"
  Hint (hidden := true) "入力例：`rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  Hint "奇数と偶数の等号は矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.succStarEven

Conclusion "外側の計算規則を適用する準備ができました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 奇数が A* に属すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 偶数である証人を取り出します。 Lean：`rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩`\n3. 整数・自然数の線形算術を確認する。 奇数と偶数の等号は矛盾します。 Lean：`omega`"
