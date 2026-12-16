import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 8
Title "単射を構造としてまとめる"

Introduction "
`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

α ↪ β は写像と単射性の証明を持つ型です。全射性は要求されません。
"

/-- 単射を構造としてまとめる。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  Hint (strict := true) "写像と単射性をまとめた構造を証人として渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.embeddingOfInj {f} {hf}⟩`"
  exact ⟨TextII.embeddingOfInj f hf⟩

NewTheorem TextII.sameSizeIffCardEq
NewDefinition TextII.SizeLE TextII.SizeLT TextII.embeddingOfInj

Conclusion "
### 証明を振り返る
入力を区別する写像とその単射性の証明を一組にまとめると、埋め込みが得られます。その存在が濃度の大小を表します。
"
