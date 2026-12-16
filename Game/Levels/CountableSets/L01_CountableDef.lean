import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 1
Title "可算性の定義"

Introduction "
「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

可算は高々可算の意味です。Lean の自然数は0始まりです。
"

/-- 可算性の定義。 -/
Statement (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  Hint (strict := true) "可算性を自然数への単射の存在に読み替える定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact countable_iff_exists_injective {α}`"
  exact countable_iff_exists_injective α

NewDefinition Countable
NewTheorem countable_iff_exists_injective

Conclusion "
### 証明を振り返る
可算とは、各元に異なる自然数の番号を付けられることです。すべての番号を使い切る必要はないので、有限集合も含まれます。
"
