import Game.Topics.Maps

World "Maps"
Level 21
Title "写像の合成の定義"

Introduction "
`f : α → β` の出力をそのまま `g : β → γ` の入力にできます。この二つをつないだ合成写像 `g ∘ f` に x を渡すと、最初に x を受け取るのはどちらでしょうか。
"

/-- 写像の合成の定義。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  Hint "合成の定義で、どちらの写像の出力がもう一方の入力になりますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.rangeRestrict

Conclusion "
### 証明を振り返る
合成 g ∘ f では x をまず f に入れ、その出力を g に渡します。右側の写像が先に作用します。
"
