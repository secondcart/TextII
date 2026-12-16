import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 15
Title "商集合を通る写像の存在"

Introduction "
可換図式 f = F ∘ projection s を、具体的な候補 F = descend s f h について確認します。
"

/-- 商集合を通る写像の存在。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  Hint (strict := true) "写像の外延性を使い、任意の入力 a に対する等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`funext a`"
  funext a
  Hint (strict := true) "両辺は商型の計算規則により等しくなります。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.descendOnRep

Conclusion "
### 紙の証明
同値な代表元で f の値が一致するので、類に対してその代表元の f の値を返す写像を定められます。射影の後でこの写像を使えば、任意の a で f(a) が復元されます。
"
