import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 11
Title "一点集合への埋め込みで濃度を比べる"

Introduction "
第10問の単射を、第18回で使った濃度の不等式に読み替えられますか。

`α ↪ Set α` は写像と単射性の証明をまとめた型です。`TextII.cantorSingletonEmbedding α` がその一例です。
"

/-- 一点集合への埋め込みで濃度を比べる。 -/
Statement (α : Type*) : TextII.SizeLE α (Set α) := by
  Hint "埋め込みの存在が目標です。第10問の単射性を備えた埋め込みを一つ渡しましょう。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.cantorSingletonEmbedding {α}⟩`"
  exact ⟨TextII.cantorSingletonEmbedding α⟩

NewDefinition TextII.cantorSingletonEmbedding

Conclusion "
### 証明を振り返る
`TextII.SizeLE α (Set α)` は埋め込みが少なくとも一つ存在するという主張です。一点集合への写像でこれを示せるので、`α` の濃度は `Set α` の濃度以下です。
"
