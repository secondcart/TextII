import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 9
Title "演習29.2(1)：商型上の単射性の必要十分条件"

Introduction "well-definedness と単射性の条件を区別しましょう。"

/-- 演習29.2(1)：商型上の単射性の必要十分条件。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  Hint "二方向の証明を組み合わせます。"
  constructor
  Hint "単射性から同値関係を得る方向です。"
  exact TextII.descendInjForward s f h
  Hint "同値関係から単射性を得る方向です。"
  exact TextII.descendInjBackward s f h

NewTheorem TextII.descendInjBackward

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
