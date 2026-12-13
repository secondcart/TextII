import Game.Topics.SetOperations

World "SetOperations"
Level 15
Title "分配法則：共通部分が外側"

Introduction "命題7.3の第一式。連言が選言に分配されることを集合に適用します。"

/-- 分配法則：共通部分が外側。表示された命題を証明してください。 -/
Statement {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  Hint "`ext x` で所属条件を比較します。"
  ext x
  Hint "`change (x ∈ A ∧ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C))` と展開します。"
  change (x ∈ A ∧ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C))
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "順方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨ha, hbc⟩` で連言を分解します。"
  rcases h with ⟨ha, hbc⟩
  Hint "`rcases {hbc} with hb | hc` で選言を場合分けします。"
  rcases hbc with hb | hc
  Hint "B の場合は `left`。"
  left
  Hint "`exact ⟨{ha}, {hb}⟩` で共通部分を示します。"
  exact ⟨ha, hb⟩
  Hint "C の場合は `right`。"
  right
  Hint "`exact ⟨{ha}, {hc}⟩` で共通部分を示します。"
  exact ⟨ha, hc⟩
  Hint "逆方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨ha, hb⟩ | ⟨ha, hc⟩` で二つの場合に分けます。"
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩
  Hint "B の場合は `exact ⟨{ha}, Or.inl {hb}⟩`。"
  exact ⟨ha, Or.inl hb⟩
  Hint "C の場合は `exact ⟨{ha}, Or.inr {hc}⟩`。"
  exact ⟨ha, Or.inr hc⟩

Conclusion "第2ワールドの命題論理の分配法則と同じ構造です。"
