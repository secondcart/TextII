import Game.Topics.Quantifiers

World "Quantifiers"
Level 16
Title "多重量化の否定"

Introduction "
量化記号は外側から否定します。変数の順番と所属範囲は変えず、∀ を ∃ に、∃ を ∀ に変えます。
"

/-- 多重量化の否定。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [TextII.notBForall]` で外側の全称量化を否定します。"
  rw [TextII.notBForall]
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp only [TextII.notBExists]` で量化の内側にある存在命題の否定を書き換えます。"
  simp only [TextII.notBExists]

NewTheorem TextII.notBForall TextII.notBExists

Conclusion "
simp only は主に指定した規則に限定して簡約します。ここでは2つの量化の否定法則を順に再利用しました。
"
