import Game.Topics.Implications

World "Implications"
Level 8
Title "同値から順方向を取り出す"

Introduction "
仮定 `h : P ↔ Q` から、左から右への含意 `h.mp : P → Q` を取り出せます。`h.mp` は含意の証明を表します。これを `apply` で使ってみましょう。
"

/-- 同値から順方向を取り出す。 -/
Statement (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  Hint "結論は同値の右側 Q です。左から右へ進む向きを選びます。"
  Hint (hidden := true) "入力例　`apply {h}.mp`"
  apply h.mp
  Hint "その向きが要求する P は、二つ目の仮定です。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp

NewTheorem Iff.mp

Conclusion "
### 証明を振り返る
`h.mp` は `P` の証明を受け取って `Q` の証明を返します。`apply h.mp` と入力すると、今のゴール `Q` を示すために必要な `P` が次のゴールになります。
"
