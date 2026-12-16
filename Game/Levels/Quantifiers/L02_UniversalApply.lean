import Game.Topics.Quantifiers

World "Quantifiers"
Level 2
Title "全称命題を特定の元に適用する"

Introduction "
`∀ x ∈ A, P x` は `∀ x : α, x ∈ A → P x` の略記です。Set α は α の元からなる集合、∈ は所属を表します。
"

/-- 全称命題を特定の元に適用する。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  Hint "を使ってゴールを所属条件に戻します。。"
  Hint (hidden := true) "`{h}` を使ってゴールを所属条件に戻します。`apply {h}`。"
  apply h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "所属条件は `{ha}` です。`exact {ha}`。"
  exact ha

Conclusion "
`exact h a ha` と一行で書くこともできます。全称命題は適用する対象と所属の証明を受け取ります。
"
