import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 1
Title "濃度の一致の定義"

Introduction "
第17回では、正の自然数全体と正の偶数全体を一対一に対応させました。二つの集合の元が違っても「同じ大きさ」と言えるのはなぜでしょうか。
"

/-- 濃度の一致の定義。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ Nonempty (α ≃ β) := by
  Hint "全単射を備えた対応が存在することを、どのように定義しましたか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.SameSize
NewTheorem TextII.succNotSurjective

Conclusion "
### 証明を振り返る
対応を一つでも作れれば、二つの型は同じ濃度です。`α ≃ β` は逆写像も含む対応の型で、`Nonempty (α ≃ β)` はそのような対応が存在するという命題です。
"
