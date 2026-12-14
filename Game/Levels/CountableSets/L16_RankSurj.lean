import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 16
Title "整数の番号付けは全射"

Introduction "整数の番号付けは全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 整数の番号付けは全射。 -/
Statement : Function.Surjective TextII.intRank := by
  Hint "任意の自然数の番号を取ります。"
  intro k
  Hint "偶数と奇数に分けます。"
  by_cases hk : k % 2 = 0
  Hint "偶数には非正整数を選びます。"
  exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩
  Hint "奇数には正整数を選びます。"
  exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩

NewTheorem TextII.intRankOdd

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
