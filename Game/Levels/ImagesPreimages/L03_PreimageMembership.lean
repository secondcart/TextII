import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 3
Title "逆像の所属条件"

Introduction "
逆像 f ⁻¹' T は T に到達するすべての入力を集めた集合です。逆写像の存在は不要です。
"

/-- 逆像の所属条件。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) (x : α) : x ∈ f ⁻¹' T ↔ f x ∈ T := by
  Hint (strict := true) "逆像 Set.preimage の定義から両辺は同じです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition Set.preimage

Conclusion "
### 証明を振り返る
逆像には、出力が T に入る入力をすべて集めます。x が与えられているので、所属を調べるために新たな入力を探す必要はありません。
"
