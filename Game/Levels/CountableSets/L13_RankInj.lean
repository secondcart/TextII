import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 13
Title "自然数への番号付けは単射"

Introduction "自然数への番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 自然数への番号付けは単射。 -/
Statement : Function.Injective TextII.intRank := by
  Hint "自然数としての番号が等しいと仮定します。"
  intro a b hab
  Hint "等号の両辺を整数に変換します。"
  have h := congrArg (fun n : ℕ => (n : ℤ)) hab
  Hint "等号の型を明示します。"
  change (TextII.intRank a : ℤ) = (TextII.intRank b : ℤ) at h
  Hint "整数の番号付けの等号に戻します。"
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  Hint "整数の番号付けの単射性を適用します。"
  exact TextII.intRankZInj h

NewTheorem TextII.intRankZInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
