import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 17
Title "商型と像の全単射は代表元の値を保つ"

Introduction "ここでの同型は集合としての全単射を指します。"

/-- 商型と像の全単射は代表元の値を保つ。 -/
Statement {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  Hint "構成した Equiv の正方向はもとの誘導写像です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.quotientRangeEquiv
NewTheorem TextII.reviewQuotientRangeBijective

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 構成した Equiv の正方向はもとの誘導写像です。 Lean：`rfl`"
