import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 11
Title "演習29.2(2)：商型上の全射性の必要十分条件"

Introduction "商型に移っても写像が到達する値は変わりません。"

/-- 演習29.2(2)：商型上の全射性の必要十分条件。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  Hint "同値の二方向を示します。"
  constructor
  Hint "直前の結果を利用します。"
  exact TextII.descendSurjForward s f h
  Hint "第16ワールドの逆方向の定理を利用します。"
  exact TextII.descendSurjective s f h

NewTheorem TextII.descendSurjForward

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
