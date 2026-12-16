import Game.Topics.SetOperations

World "SetOperations"
Level 17
Title "対称差：どちらか一方だけに属する"

Introduction "対称差は (A ∖ B) ∪ (B ∖ A) です。TextII.symDiffLocal はこの定義をそのまま表す講義用の集合です。両方に属する元は対称差には含まれません。"

/-- 対称差：どちらか一方だけに属する。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ TextII.symDiffLocal A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  Hint "定義上同じ命題なので  で確認できます。"
  Hint (hidden := true) "定義上同じ命題なので `rfl` で確認できます。"
  rfl

NewDefinition TextII.symDiffLocal

Conclusion "対称差は排他的な「または」に対応します。通常の和集合とは異なります。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"
