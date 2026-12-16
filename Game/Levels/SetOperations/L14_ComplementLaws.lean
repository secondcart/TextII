import Game.Topics.SetOperations

World "SetOperations"
Level 14
Title "論理版De Morganを補集合に応用する"

Introduction "前二問は任意の U に関する補集合でした。ここでは型全体に対する二つの法則を、すでに第2ワールドで証明した論理版の定理で示します。"

/-- 論理版De Morganを補集合に応用する。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの集合等式に分けます。"
  constructor
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で第一式を所属の同値にします。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change ¬ (x ∈ A ∨ x ∈ B) ↔ (x ∉ A ∧ x ∉ B)` と展開します。"
  change (¬ (x ∈ A ∨ x ∈ B)) ↔ (x ∉ A ∧ x ∉ B)
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact TextII.deMorganOr (x ∈ A) (x ∈ B)` で論理版の法則を適用します。"
  exact TextII.deMorganOr (x ∈ A) (x ∈ B)
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "第二式も `ext x`。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change ¬ (x ∈ A ∧ x ∈ B) ↔ (x ∉ A ∨ x ∉ B)` と展開します。"
  change (¬ (x ∈ A ∧ x ∈ B)) ↔ (x ∉ A ∨ x ∉ B)
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact TextII.deMorganAnd (x ∈ A) (x ∈ B)` で論理版の法則を適用します。"
  exact TextII.deMorganAnd (x ∈ A) (x ∈ B)

Conclusion "集合版の法則は、外延性と論理版の法則から導けます。第二式は利用した定理を通じて古典論理に依存します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 Lean：`constructor`\n2. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n3. 定義上等しい具体的な式に読み替える。 Lean：`change (¬ (x ∈ A ∨ x ∈ B)) ↔ (x ∉ A ∧ x ∉ B)`\n4. 得られた証明を現在の結論に適用する。 Lean：`exact TextII.deMorganOr (x ∈ A) (x ∈ B)`\n5. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n6. 定義上等しい具体的な式に読み替える。 Lean：`change (¬ (x ∈ A ∧ x ∈ B)) ↔ (x ∉ A ∨ x ∉ B)`\n7. 得られた証明を現在の結論に適用する。 Lean：`exact TextII.deMorganAnd (x ∈ A) (x ∈ B)`"
