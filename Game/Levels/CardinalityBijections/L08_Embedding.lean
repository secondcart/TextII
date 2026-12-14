import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 8
Title "単射を構造としてまとめる"

Introduction "α ↪ β は写像と単射性の証明を持つ型です。全射性は要求されません。"

/-- 単射を構造としてまとめる。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  Hint "写像と単射性をまとめた構造を証人として渡します。"
  exact ⟨TextII.embeddingOfInj f hf⟩

NewTheorem TextII.sameSizeIffCardEq
NewDefinition TextII.SizeLE TextII.SizeLT TextII.embeddingOfInj

Conclusion "ここで証明した内容を次の問題でも利用します。"
