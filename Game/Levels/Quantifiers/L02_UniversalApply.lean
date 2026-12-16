import Game.Topics.Quantifiers

World "Quantifiers"
Level 2
Title "全称命題を特定の元に適用する"

Introduction "
`∀ x ∈ A, P x` は `∀ x : α, x ∈ A → P x` の略記です。Set α は α の元からなる集合、∈ は所属を表します。
"

/-- 全称命題を特定の元に適用する。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  Hint (strict := true) "仮定は A に属するすべての元に使えます。求める P a に合わせて、その元を a にします。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "適用に必要な条件は a が A に属することです。これは最初から分かっています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha

Conclusion "
### 紙の証明
A のすべての元で P が成り立つ。特に a を代入すれば、a が A に属するなら P(a) が成り立つという含意を得る。仮定で a の所属も分かっているので結論が従う。

`exact h a ha` と一行で書くこともできます。全称命題は適用する対象と所属の証明を受け取ります。
"
