import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 5
Title "命題とその否定は同値にならない"

Introduction "命題とその否定は同値にならない。定義と仮定の意味を確認しながら証明しましょう。"

/-- 命題とその否定は同値にならない。 -/
Statement (P : Prop) : ¬ (P ↔ ¬ P) := by
  Hint "同値が成り立つと仮定し、矛盾を示します。"
  intro h
  Hint "直前の定理により P の否定を得ます。"
  have hn : ¬ P := TextII.cantorNegOfIff P h
  Hint "同値の逆方向から今度は P が得られます。"
  have hp : P := h.mpr hn
  Hint "否定の証明 hn に hp を適用します。"
  exact hn hp

NewTheorem TextII.cantorNegOfIff

Conclusion "P ↔ ¬ P が成立すると矛盾します。この論理を対角集合の証明に使います。"
