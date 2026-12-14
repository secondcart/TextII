import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 29
Title "対角線の番号付けは全射"

Introduction "対角線の番号付けは全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 対角線の番号付けは全射。 -/
Statement : Function.Surjective TextII.diagCode := by
  Hint "任意の自然数の番号を取ります。"
  intro k
  Hint "0の原像と帰納段階で、すべての番号に原像があることを示します。"
  exact Nat.rec (motive := fun n => ∃ p : ℕ × ℕ, TextII.diagCode p = n) ⟨(0, 0), rfl⟩ TextII.diagSurjStep k

NewTheorem TextII.diagSurjStep

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
