import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 20
Title "演習28.6-E：具体的な全単射"

Introduction "これで教科書の奇数・偶数への対応が全単射であることが示せました。"

/-- 演習28.6-E：具体的な全単射。 -/
Statement : Function.Bijective TextII.parityMap := by
  Hint "単射性と全射性を組み合わせます。"
  exact ⟨TextII.parityInj, TextII.paritySurj⟩

NewTheorem TextII.paritySurj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
