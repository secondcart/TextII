import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 14
Title "商型からの写像：代表元での値"

Introduction "
商型への射影は元を同値類に送ります。商型から写像を作るには、同じ類のどの代表元で計算しても値が等しい必要があります。

descend は Quotient.lift を用いた学習用の定義です。
"

/-- 商型からの写像：代表元での値。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  Hint (strict := true) "定義と計算規則を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.descend

Conclusion "
### 証明を振り返る
商集合上で値を求める際は、代表元に戻して元の写像で計算できます。代表元の選び方に依存しないことがこの計算を正当化します。
"
