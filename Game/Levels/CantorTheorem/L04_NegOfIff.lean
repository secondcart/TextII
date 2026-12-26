import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 4
Title "同値の順方向から否定を得る"

Introduction "
もし `P ↔ ¬ P` が成り立つとしたら、`P` の証明を同値の順方向に渡すと何が起こりますか。

まず `¬ P` を示します。ここでは同値の逆方向を使わずに進められます。
"

/-- 同値の順方向から否定を得る。 -/
Statement (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  Hint "否定を示すため、{P} が成り立つと仮定しましょう。"
  Hint (hidden := true) "入力例　`intro hp`"
  intro hp
  Hint (strict := true) "同値の順方向に {hp} を渡すと、同じ命題を否定できます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {P} := {h}.mp {hp}`"
  have hn : ¬ P := h.mp hp
  Hint "得られた否定 {hn} に、出発点の証明 {hp} を渡します。"
  Hint (hidden := true) "入力例　`exact {hn} {hp}`"
  exact hn hp

Conclusion "
### 証明を振り返る
`hp : P` を受け取ると、`h.mp hp` は `¬ P` を証明します。そこへ `hp` を渡せば矛盾です。こうして `P → False`、つまり `¬ P` が得られます。排中律は使いません。
"
