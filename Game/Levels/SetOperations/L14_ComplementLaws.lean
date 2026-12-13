import Game.Topics.SetOperations

World "SetOperations"
Level 14
Title "論理版De Morganを補集合に応用する"

Introduction "前二問は任意の U に関する補集合でした。ここでは型全体に対する二つの法則を、すでに第2ワールドで証明した論理版の定理で示します。"

/-- 論理版De Morganを補集合に応用する。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  Hint "`constructor` で二つの集合等式に分けます。"
  constructor
  Hint "`ext x` で第一式を所属の同値にします。"
  ext x
  Hint "`change ¬ (x ∈ A ∨ x ∈ B) ↔ (x ∉ A ∧ x ∉ B)` と展開します。"
  change (¬ (x ∈ A ∨ x ∈ B)) ↔ (x ∉ A ∧ x ∉ B)
  Hint "`exact TextII.deMorganOr (x ∈ A) (x ∈ B)` で論理版の法則を適用します。"
  exact TextII.deMorganOr (x ∈ A) (x ∈ B)
  Hint "第二式も `ext x`。"
  ext x
  Hint "`change ¬ (x ∈ A ∧ x ∈ B) ↔ (x ∉ A ∨ x ∉ B)` と展開します。"
  change (¬ (x ∈ A ∧ x ∈ B)) ↔ (x ∉ A ∨ x ∉ B)
  Hint "`exact TextII.deMorganAnd (x ∈ A) (x ∈ B)` で論理版の法則を適用します。"
  exact TextII.deMorganAnd (x ∈ A) (x ∈ B)

Conclusion "集合版の法則は、外延性と論理版の法則から導けます。第二式は利用した定理を通じて古典論理に依存します。"
