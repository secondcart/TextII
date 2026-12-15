import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 13
Title "像の元の等号からファイバーの同値関係"

Introduction "同じ値に写る元を同一視する関係です。"

/-- 像の元の等号からファイバーの同値関係。 -/
Statement {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  Hint "部分型の値だけを比較します。"
  exact congrArg (fun y : Set.range f => y.val) h

NewTheorem TextII.descendRange

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
