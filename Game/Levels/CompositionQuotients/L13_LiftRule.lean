import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 13
Title "Quotient.lift の計算規則"

Introduction "
元の写像 f と同値な代表元で値が一致する証明 h を渡すことで、商型からの写像が定義できます。
"

/-- Quotient.lift の計算規則。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : Quotient.lift (s := s) f h (Quotient.mk s a) = f a := by
  Hint (strict := true) "商型の計算規則によって両辺が定義上等しくなります。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition Quotient.lift
NewTheorem TextII.projectionSurjective

Conclusion "
### 証明を振り返る
同値な入力で値が一致することを示せば、商の上に写像を定められます。代表元から作った類での値は、元の写像をその代表元に適用した値です。
"
