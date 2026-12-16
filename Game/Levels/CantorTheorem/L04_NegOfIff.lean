import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 4
Title "論理の準備：P と否定の同値から否定を得る"

Introduction "同値 P ↔ ¬ P を仮定して、その順方向だけを使って ¬ P を証明します。排中律は必要ありません。"

/-- 論理の準備：P と否定の同値から否定を得る。 -/
Statement (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  Hint "否定を証明するため、P が成立すると仮定します。"
  Hint (hidden := true) "入力例：`intro hp`。変数名は画面に合わせてください。"
  intro hp
  Hint (strict := true) "同値の順方向を hp に適用すると P の否定が得られます。"
  Hint (hidden := true) "入力例：`have hn : ¬ P := h.mp hp`。変数名は画面に合わせてください。"
  have hn : ¬ P := h.mp hp
  Hint "P と P の否定から矛盾を得ます。"
  Hint (hidden := true) "入力例：`exact hn hp`。変数名は画面に合わせてください。"
  exact hn hp


Conclusion "論理の準備：P と否定の同値から否定を得るを確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 否定を証明するため、P が成立すると仮定します。 Lean：`intro hp`\n2. 後で利用する中間結果を証明する。 同値の順方向を hp に適用すると P の否定が得られます。 Lean：`have hn : ¬ P := h.mp hp`\n3. 得られた証明を現在の結論に適用する。 P と P の否定から矛盾を得ます。 Lean：`exact hn hp`"
