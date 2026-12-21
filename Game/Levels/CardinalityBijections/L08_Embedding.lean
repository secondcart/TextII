import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 8
Title "単射を構造としてまとめる"

Introduction "
全単射を求める代わりに、出力の重複だけを禁止すると、どちらの型の方が大きいと言えますか。`α ↪ β` は写像とその単射性をまとめた型です。
"

/-- 単射を構造としてまとめる。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  Hint "写像と単射性をまとめた構造を証人として渡します。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.embeddingOfInj {f} {hf}⟩`"
  exact ⟨TextII.embeddingOfInj f hf⟩

NewTheorem TextII.sameSizeIffCardEq
NewDefinition TextII.SizeLE TextII.SizeLT TextII.embeddingOfInj

Conclusion "
### 証明を振り返る
α の元を重ならないように β に置ければ、α の濃度は β の濃度以下です。`TextII.SizeLE α β` はこの埋め込みの存在を表します。さらに濃度が等しくないとき、`TextII.SizeLT α β` と書きます。
"
