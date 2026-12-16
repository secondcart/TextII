import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 4
Title "論理の準備：P と否定の同値から否定を得る"

Introduction "
同値 P ↔ ¬ P を仮定して、その順方向だけを使って ¬ P を証明します。排中律は必要ありません。
"

/-- 論理の準備：P と否定の同値から否定を得る。 -/
Statement (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  Hint (strict := true) "否定を証明するため、{P} が成立すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hp`"
  intro hp
  Hint (strict := true) "同値の順方向を {hp} に適用すると {P} の否定が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {P} := {h}.mp {hp}`"
  have hn : ¬ P := h.mp hp
  Hint (strict := true) "{P} と {P} の否定から矛盾を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn} {hp}`"
  exact hn hp

Conclusion "
### 証明を振り返る
P とその否定が同値だと仮定します。もし P なら順方向から ¬P も得られて矛盾するので、まず ¬P が導かれます。
"
