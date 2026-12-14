import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 13
Title "Quotient.lift の計算規則"

Introduction "元の写像 f と同値な代表元で値が一致する証明 h を渡すことで、商型からの写像が定義できます。"

/-- Quotient.lift の計算規則。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : Quotient.lift (s := s) f h (Quotient.mk s a) = f a := by
  Hint "商型の計算規則によって両辺が定義上等しくなります。"
  rfl

NewDefinition Quotient.lift
NewTheorem TextII.projectionSurjective

Conclusion "代表元によらない証明 h が定義に必要です。"
