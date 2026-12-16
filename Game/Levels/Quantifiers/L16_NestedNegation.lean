import Game.Topics.Quantifiers

World "Quantifiers"
Level 16
Title "多重量化の否定"

Introduction "
量化記号は外側から否定します。変数の順番と所属範囲は変えず、∀ を ∃ に、∃ を ∀ に変えます。
"

/-- 多重量化の否定。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  Hint (strict := true) "外側の「A のすべての x」を否定すると、内側が成立しない x が A に一つ見つかります。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.notBForall]`"
  rw [TextII.notBForall]
  Hint (strict := true) "その x を固定したまま、B の中の存在の否定を、B のすべての元に対する否定に直します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.notBExists]`"
  simp only [TextII.notBExists]

NewTheorem TextII.notBForall TextII.notBExists

Conclusion "
### 証明を振り返る
A のすべての x に対して B の中で相手が見つかることを否定すると、相手の見つからない x が A に一つあります。その x では B のどの y も条件を満たしません。
"
