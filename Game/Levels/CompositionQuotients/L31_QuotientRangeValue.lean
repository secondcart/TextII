import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 31
Title "補充：商型から像への写像の値"

Introduction "先ほどの代表元によらない証明を使って quotientToRange を定義しました。"

/-- 補充：商型から像への写像の値。 -/
Statement {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  Hint "商型の計算規則を利用します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.quotientToRange
NewTheorem TextII.toRangeRespect

Conclusion "商型上の写像が元の写像に対応することを確認しました。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 商型の計算規則を利用します。 Lean：`rfl`"
