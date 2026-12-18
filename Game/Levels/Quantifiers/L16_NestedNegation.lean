import Game.Topics.Quantifiers

World "Quantifiers"
Level 16
Title "多重量化の否定"

Introduction "
変数の順番と範囲を保ち、外側の量化記号から順に否定を内側へ移します。まず第12問の定理を使い、次に第13問の定理を使いましょう。
"

/-- 多重量化の否定。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  Hint "外側の「A のすべての x」を否定すると、内側が成立しない x が A に一つ見つかります。"
  Hint (hidden := true) "入力例　`rw [TextII.notBForall]`"
  rw [TextII.notBForall]
  Hint "今度は `∃ x` の内側です。固定した `x` に対して、`B` に相手がいないことを、`B` のどの元も条件を満たさないという形に直しましょう。"
  Hint (hidden := true) "入力例　`simp only [TextII.notBExists]`"
  simp only [TextII.notBExists]

NewTheorem TextII.notBForall TextII.notBExists

Conclusion "
### 証明を振り返る
`A` のすべての元に `B` の中で相手が見つかることを否定すると、相手の見つからない `x ∈ A` が一つあります。その `x` では、どの `y ∈ B` も条件を満たしません。

最初の `rw [TextII.notBForall]` の後、書き換えたい `¬ (∃ y ∈ B, P x y)` は `∃ x` の内側にあり、そこで束縛された `x` に依存します。通常の `rw` はこの位置に届きません。`simp only [TextII.notBExists]` なら、量化記号の内側に入って指定した定理で書き換えられます。
"
