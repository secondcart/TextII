import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 1
Title "可算性の定義"

Introduction "
3 個しか元がない集合も、自然数を使って数えられるでしょうか。ここで「可算」は「高々可算」を意味し、番号を 0 から付けて、使わない番号が残っても構いません。
"

/-- 可算性の定義。 -/
Statement (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  Hint "可算性を自然数への単射の存在に読み替える定理を適用します。"
  Hint (hidden := true) "入力例　`exact countable_iff_exists_injective {α}`"
  exact countable_iff_exists_injective α

NewDefinition Countable
NewTheorem countable_iff_exists_injective

Conclusion "
### 証明を振り返る
`Countable α` が求めるのは、異なる元には異なる番号が付くことです。`α → ℕ` の単射があればよいので、番号を余らせても、元が一つもなくても可算です。
"
