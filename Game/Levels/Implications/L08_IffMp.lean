import Game.Topics.Implications

World "Implications"
Level 8
Title "同値から順方向を取り出す"

Introduction "
同値 h : P ↔ Q から `h.mp : P → Q` を取り出せます。`.mp` は tactic ではなく証明の項を作る記法です。
"

/-- 同値から順方向を取り出す。表示された命題を証明してください。 -/
Statement (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {h}.mp` でゴール Q を P にします。"
  apply h.mp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で P を示します。"
  exact hp

NewTheorem Iff.mp

Conclusion "
`apply h.mp` は Q を示すために P を示せばよい、という逆向きのゴール操作です。含意そのものは P → Q であり、向きは変わりません。
"
