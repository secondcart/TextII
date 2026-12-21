import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 13
Title "Quotient.lift の計算規則"

Introduction "
代表元 a の値 `f a` を、その類の値にしたいとします。別の代表元 b で計算してもよいのはなぜでしょうか。`Quotient.lift` は `f` と、その条件の証明 `h` から商型上の写像を作ります。
"

/-- Quotient.lift の計算規則。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : Quotient.lift (s := s) f h (Quotient.mk s a) = f a := by
  Hint "`Quotient.lift` に、代表元が分かっている類を渡すと何が計算されますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition Quotient.lift
NewTheorem TextII.projectionSurjective

Conclusion "
### 証明を振り返る
同値な入力で値が一致することを示せば、商の上に写像を定められます。代表元から作った類での値は、元の写像をその代表元に適用した値です。
"
