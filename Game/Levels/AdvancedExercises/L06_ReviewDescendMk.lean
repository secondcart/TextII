import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 6
Title "商型の代表元に対する計算規則"

Introduction "第16ワールドで定義した descend と projection を再利用します。"

/-- 商型の代表元に対する計算規則。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  Hint "商型上の写像の定義を思い出しましょう。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.productMapUnitSurj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 商型上の写像の定義を思い出しましょう。 Lean：`rfl`"
