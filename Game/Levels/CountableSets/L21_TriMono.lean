import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 21
Title "三角数の単調性"

Introduction "三角数の単調性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 三角数の単調性。 -/
Statement : Monotone TextII.tri := by
  Hint "隣り合う自然数の比較に帰着します。"
  apply monotone_nat_of_le_succ
  Hint "任意の段階を取ります。"
  intro n
  Hint "再帰定義を一段展開します。"
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  Hint "自然数の加法によって値は減りません。"
  omega

NewDefinition Monotone
NewTheorem monotone_nat_of_le_succ TextII.triTwice

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
