import Game.Topics.SetOperations

World "SetOperations"
Level 17
Title "対称差：どちらか一方だけに属する"

Introduction "
対称差は (A ∖ B) ∪ (B ∖ A) です。 `TextII.symDiffLocal` はこの定義を表す講義用の集合です。二つの集合の両方に入る元と、片方だけに入る元は、それぞれどうなるでしょうか。
"

/-- 対称差：どちらか一方だけに属する。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ TextII.symDiffLocal A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  Hint "二つの差集合それぞれへの所属を考え、どちらかの差集合に入る条件と右辺を比較しましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.symDiffLocal

NewTheorem TextII.unionDistribInter

Conclusion "
### 証明を振り返る
対称差には A だけの元と B だけの元が入り、両方に共通する元は入りません。通常の和集合から共通部分を取り除いたものと考えることもできます。
"
