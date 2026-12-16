import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 14
Title "偶数番号の原像"

Introduction "偶数番号の原像。各段階で仮定とゴールの対応を確認しましょう。"

/-- 偶数番号の原像。 -/
Statement (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  Hint (strict := true) "商は非負なのでその負数は非正です。"
  Hint (hidden := true) "入力例：`have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega`。変数名は画面に合わせてください。"
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  Hint (strict := true) "整数への変換の等式を得ます。"
  Hint (hidden := true) "入力例：`have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))`。変数名は画面に合わせてください。"
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  Hint "非正整数の番号は-2倍です。"
  Hint (hidden := true) "入力例：`rw [TextII.intRankZ, if_neg hz] at h`。変数名は画面に合わせてください。"
  rw [TextII.intRankZ, if_neg hz] at h
  Hint "余り0の条件から番号がkになることを示します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.intRankInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 商は非負なのでその負数は非正です。 Lean：`have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega`\n2. 後で利用する中間結果を証明する。 整数への変換の等式を得ます。 Lean：`have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))`\n3. 等式または同値を用いて書き換える。 非正整数の番号は-2倍です。 Lean：`rw [TextII.intRankZ, if_neg hz] at h`\n4. 整数・自然数の線形算術を確認する。 余り0の条件から番号がkになることを示します。 Lean：`omega`"
