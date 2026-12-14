import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 14
Title "偶数番号の原像"

Introduction "偶数番号の原像。各段階で仮定とゴールの対応を確認しましょう。"

/-- 偶数番号の原像。 -/
Statement (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  Hint "商は非負なのでその負数は非正です。"
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  Hint "整数への変換の等式を得ます。"
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  Hint "非正整数の番号は-2倍です。"
  rw [TextII.intRankZ, if_neg hz] at h
  Hint "余り0の条件から番号がkになることを示します。"
  omega

NewTheorem TextII.intRankInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
