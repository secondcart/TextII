import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 15
Title "奇数番号の原像"

Introduction "奇数番号の原像。各段階で仮定とゴールの対応を確認しましょう。"

/-- 奇数番号の原像。 -/
Statement (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  Hint (strict := true) "商に1を加えると正です。"
  Hint (hidden := true) "入力例：`have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega`。変数名は画面に合わせてください。"
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  Hint (strict := true) "整数への変換の等式を得ます。"
  Hint (hidden := true) "入力例：`have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)`。変数名は画面に合わせてください。"
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  Hint "正整数の番号は2倍して1を引いた値です。"
  Hint (hidden := true) "入力例：`rw [TextII.intRankZ, if_pos hz] at h`。変数名は画面に合わせてください。"
  rw [TextII.intRankZ, if_pos hz] at h
  Hint "余りが1なので番号はkに一致します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.intRankEven

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 商に1を加えると正です。 Lean：`have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega`\n2. 後で利用する中間結果を証明する。 整数への変換の等式を得ます。 Lean：`have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)`\n3. 等式または同値を用いて書き換える。 正整数の番号は2倍して1を引いた値です。 Lean：`rw [TextII.intRankZ, if_pos hz] at h`\n4. 整数・自然数の線形算術を確認する。 余りが1なので番号はkに一致します。 Lean：`omega`"
