import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 17
Title "商型と像の全単射は代表元の値を保つ"

Introduction "ここでの同型は集合としての全単射を指します。"

/-- 商型と像の全単射は代表元の値を保つ。 -/
Statement {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  Hint "構成した Equiv の正方向はもとの誘導写像です。"
  rfl

NewDefinition TextII.quotientRangeEquiv
NewTheorem TextII.reviewQuotientRangeBijective

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
