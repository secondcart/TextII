import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 14
Title "商型からの写像：代表元での値"

Introduction "descend は Quotient.lift を用いた学習用の定義です。"

/-- 商型からの写像：代表元での値。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  Hint "定義と計算規則を利用します。"
  rfl

NewDefinition TextII.descend

Conclusion "商型上の写像の値は元の写像の値と一致します。"
