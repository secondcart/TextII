import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 31
Title "補充：商型から像への写像の値"

Introduction "先ほどの代表元によらない証明を使って quotientToRange を定義しました。"

/-- 補充：商型から像への写像の値。 -/
Statement {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  Hint "商型の計算規則を利用します。"
  rfl

NewDefinition TextII.quotientToRange
NewTheorem TextII.toRangeRespect

Conclusion "商型上の写像が元の写像に対応することを確認しました。"
