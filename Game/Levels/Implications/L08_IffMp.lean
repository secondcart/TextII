import Game.Topics.Implications

World "Implications"
Level 8
Title "同値から順方向を取り出す"

Introduction "
同値 h : P ↔ Q から `h.mp : P → Q` を取り出せます。`.mp` は tactic ではなく証明の項を作る記法です。
"

/-- 同値から順方向を取り出す。 -/
Statement (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  Hint (strict := true) "結論は同値の右側 Q です。左から右へ進む向きを選びます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}.mp`"
  apply h.mp
  Hint (strict := true) "その向きが要求する P は、二つ目の仮定です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

NewTheorem Iff.mp

Conclusion "
### 証明を振り返る
`apply h.mp` は Q を示すために P を示せばよい、という逆向きのゴール操作です。含意そのものは P → Q であり、向きは変わりません。
"
