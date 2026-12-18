import Game.Doc.CoreObjects
import Game.Topics.Quantifiers

World "Quantifiers"
Level 2
Title "全称命題を特定の元に適用する"

Introduction "
`∀ x ∈ A, P x` は `∀ x : α, x ∈ A → P x` の略記です。`Set α` は α の元からなる集合、∈ は所属を表します。
"

/-- 全称命題を特定の元に適用する。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  Hint "仮定は A に属するすべての元に使えます。求める P a に合わせて、その元を a にします。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "適用に必要な条件は a が A に属することです。これは最初から分かっています。"
  Hint (hidden := true) "入力例　`exact {ha}`"
  exact ha

NewDefinition Set

Conclusion "
### 紙の証明
集合 `A` のすべての元で `P` が成り立ちます。特に `a` を代入すると、`a ∈ A → P a` が得られます。仮定から `a ∈ A` が分かるので、`P a` が成り立ちます。

Lean では `exact h a ha` とも書けます。`h` に元 `a` と、その元が集合に属する証明 `ha` を順に渡しています。
"
