import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 31
Title "商型から像への写像の値"

Introduction "
第30問で `TextII.toRange f` を商の上に降ろせると分かりました。その写像 `TextII.quotientToRange f` に a の類を渡して、第13問の計算規則を確かめましょう。
"

/-- 商型から像への写像の値。 -/
Statement {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  Hint "第13問の計算規則で、代表元 {a} にどの写像を使うかを確認しましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.quotientToRange
NewTheorem TextII.toRangeRespect

Conclusion "
### 証明を振り返る
a の同値類を像へ送ると、その値は `f a` です。この計算式を使うと、商上の単射性と全射性を元の写像の言葉で調べられます。
"
