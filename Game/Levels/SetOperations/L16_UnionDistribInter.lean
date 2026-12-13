import Game.Topics.SetOperations

World "SetOperations"
Level 16
Title "分配法則：和集合が外側"

Introduction "命題7.3の第二式。講座の構成的な別証明を採用します。与えられた選言を分解すれば、一般の排中律を利用する必要はありません。"

/-- 分配法則：和集合が外側。表示された命題を証明してください。 -/
Statement {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  Hint "`ext x` で所属条件を比較します。"
  ext x
  Hint "`change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))` と展開します。"
  change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "順方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ha | ⟨hb, hc⟩` で場合分けします。"
  rcases h with ha | ⟨hb, hc⟩
  Hint "A に属すれば両方の和集合に属します。`exact ⟨Or.inl {ha}, Or.inl {ha}⟩`。"
  exact ⟨Or.inl ha, Or.inl ha⟩
  Hint "B と C に属する場合は `exact ⟨Or.inr {hb}, Or.inr {hc}⟩`。"
  exact ⟨Or.inr hb, Or.inr hc⟩
  Hint "逆方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨hab, hac⟩` で二つの選言を取り出します。"
  rcases h with ⟨hab, hac⟩
  Hint "`rcases {hab} with ha | hb` で一つ目を場合分けします。"
  rcases hab with ha | hb
  Hint "A の場合は `exact Or.inl {ha}`。"
  exact Or.inl ha
  Hint "B の場合には二つ目も分解します。`rcases {hac} with ha | hc`。"
  rcases hac with ha | hc
  Hint "A の場合は `exact Or.inl {ha}`。"
  exact Or.inl ha
  Hint "B と C の場合は `exact Or.inr ⟨{hb}, {hc}⟩`。"
  exact Or.inr ⟨hb, hc⟩

Conclusion "二種類の分配法則が成立します。今回の証明では by_cases ではなく、すでに与えられた選言を rcases で分解しました。"
