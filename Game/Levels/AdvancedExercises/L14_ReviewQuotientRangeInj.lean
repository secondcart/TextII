import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 14
Title "単射条件を使って商型から像への単射を再構成"

Introduction "第16ワールドの定理を今回の一般的な単射条件で再構成します。"

/-- 単射条件を使って商型から像への単射を再構成。 -/
Statement {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  Hint "誘導写像の単射条件を適用します。"
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  Hint "同じ値を持つ代表元を取ります。"
  intro a b h
  Hint "直前の補助定理を使います。"
  exact TextII.reviewRangeFiber f a b h

NewTheorem TextII.reviewRangeFiber

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
