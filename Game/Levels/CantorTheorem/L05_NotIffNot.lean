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
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "直前の定理により P の否定を得ます。"
  Hint (hidden := true) "入力例：`have hn : ¬ P := TextII.cantorNegOfIff P h`。変数名は画面に合わせてください。"
  have hn : ¬ P := TextII.cantorNegOfIff P h
  Hint (strict := true) "同値の逆方向から今度は P が得られます。"
  Hint (hidden := true) "入力例：`have hp : P := h.mpr hn`。変数名は画面に合わせてください。"
  have hp : P := h.mpr hn
  Hint "否定の証明 hn に hp を適用します。"
  Hint (hidden := true) "入力例：`exact hn hp`。変数名は画面に合わせてください。"
  exact hn hp

NewTheorem TextII.cantorNegOfIff

Conclusion "P ↔ ¬ P が成立すると矛盾します。この論理を対角集合の証明に使います。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 同値が成り立つと仮定し、矛盾を示します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 直前の定理により P の否定を得ます。 Lean：`have hn : ¬ P := TextII.cantorNegOfIff P h`\n3. 後で利用する中間結果を証明する。 同値の逆方向から今度は P が得られます。 Lean：`have hp : P := h.mpr hn`\n4. 得られた証明を現在の結論に適用する。 否定の証明 hn に hp を適用します。 Lean：`exact hn hp`"
