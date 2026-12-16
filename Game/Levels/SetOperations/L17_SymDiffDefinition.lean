import Game.Topics.SetOperations

World "SetOperations"
Level 17
Title "対称差：どちらか一方だけに属する"

Introduction "
対称差は (A ∖ B) ∪ (B ∖ A) です。TextII.symDiffLocal はこの定義をそのまま表す講義用の集合です。両方に属する元は対称差には含まれません。
"

/-- 対称差：どちらか一方だけに属する。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ TextII.symDiffLocal A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  Hint (strict := true) "対称差は、A だけに入る場合と B だけに入る場合の和集合です。定義をたどると右辺そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.symDiffLocal

Conclusion "
### 証明を振り返る
対称差には A だけの元と B だけの元が入り、両方に共通する元は入りません。通常の和集合から共通部分を取り除いたものと考えることもできます。
"
