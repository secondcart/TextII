import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 10
Title "商型上の全射性から元の全射性"

Introduction "商写像そのものは常に全射です。"

/-- 商型上の全射性から元の全射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  Hint "終域の任意の元を取ります。"
  intro y
  Hint "商型上の原像を選びます。"
  rcases hf y with ⟨x,hx⟩
  Hint "商写像の全射性から代表元を取ります。"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint "代表元に関する等式に直します。"
  rw [← ha] at hx
  Hint "元の写像の原像が得られました。"
  exact ⟨a,hx⟩

NewTheorem TextII.descendInjIff

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
