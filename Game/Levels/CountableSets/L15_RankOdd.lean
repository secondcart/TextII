import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 15
Title "奇数番号の原像"

Introduction "奇数番号の原像。各段階で仮定とゴールの対応を確認しましょう。"

/-- 奇数番号の原像。 -/
Statement (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  Hint "商に1を加えると正です。"
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  Hint "整数への変換の等式を得ます。"
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  Hint "正整数の番号は2倍して1を引いた値です。"
  rw [TextII.intRankZ, if_pos hz] at h
  Hint "余りが1なので番号はkに一致します。"
  omega

NewTheorem TextII.intRankEven

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
