import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 46
Title "有理数の稠密性"

Introduction "有理数の稠密性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 有理数の稠密性。 -/
Statement (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  Hint "二つの有理数の中点を選びます。"
  refine ⟨(a + b) / 2, ?_, ?_⟩
  Hint "中点がaより大きいことを示します。"
  linarith
  Hint "中点がbより小さいことを示します。"
  linarith

NewTheorem TextII.rationalsCountablyInfinite

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
