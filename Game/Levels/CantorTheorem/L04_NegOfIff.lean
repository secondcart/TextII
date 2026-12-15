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
  intro hp
  Hint "同値の順方向を hp に適用すると P の否定が得られます。"
  have hn : ¬ P := h.mp hp
  Hint "P と P の否定から矛盾を得ます。"
  exact hn hp


Conclusion "論理の準備：P と否定の同値から否定を得るを確認しました。"
