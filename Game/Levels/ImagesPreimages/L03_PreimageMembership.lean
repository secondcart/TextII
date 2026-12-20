import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 3
Title "逆像の所属条件"

Introduction "
出力の集合 T を先に決め、そこに届く入力をすべて集めた集合を**逆像**と呼びます。`Set.preimage f T` の記法は `f ⁻¹' T` です。第14回の逆写像が存在しなくても、入力 x を一つ決めれば所属を判定できるのはなぜでしょうか。
"

/-- 逆像の所属条件。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) (x : α) : x ∈ f ⁻¹' T ↔ f x ∈ T := by
  Hint "`Set.preimage` の定義で、出力が集合に入る条件を読み取ってください。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition Set.preimage

Conclusion "
### 証明を振り返る
逆像には、出力が T に入る入力をすべて集めます。x が与えられているので、所属を調べるために新たな入力を探す必要はありません。
"
