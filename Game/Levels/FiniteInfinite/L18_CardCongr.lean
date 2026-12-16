import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 18
Title "既存定理による要素数の一致"

Introduction "命題17.2の数学的な証明を済ませたので、Mathlibの既存定理を利用する別解も学びます。"

/-- 既存定理による要素数の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  Hint "全単射による要素数の一致を既存定理で得ます。"
  Hint (hidden := true) "入力例：`exact Fintype.card_congr e`。変数名は画面に合わせてください。"
  exact Fintype.card_congr e

NewTheorem TextII.numberingUnique Fintype.card_congr

Conclusion "以降は必要に応じてこの定理を再利用できます。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 全単射による要素数の一致を既存定理で得ます。 Lean：`exact Fintype.card_congr e`"
