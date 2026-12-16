import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 8
Title "単射を構造としてまとめる"

Introduction "α ↪ β は写像と単射性の証明を持つ型です。全射性は要求されません。"

/-- 単射を構造としてまとめる。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  Hint "写像と単射性をまとめた構造を証人として渡します。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.embeddingOfInj f hf⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.embeddingOfInj f hf⟩

NewTheorem TextII.sameSizeIffCardEq
NewDefinition TextII.SizeLE TextII.SizeLT TextII.embeddingOfInj

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 写像と単射性をまとめた構造を証人として渡します。 Lean：`exact ⟨TextII.embeddingOfInj f hf⟩`"
