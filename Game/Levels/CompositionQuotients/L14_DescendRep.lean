import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 14
Title "商型からの写像：代表元での値"

Introduction "descend は Quotient.lift を用いた学習用の定義です。"

/-- 商型からの写像：代表元での値。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  Hint "定義と計算規則を利用します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.descend

Conclusion "商型上の写像の値は元の写像の値と一致します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 定義と計算規則を利用します。 Lean：`rfl`"
