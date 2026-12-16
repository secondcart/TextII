import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 5
Title "命題とその否定は同値にならない"

Introduction "
P が真でも偽でも矛盾が生じることを調べます。まず P の証明があったらその否定をどう作れるか考えます。
"

/-- 命題とその否定は同値にならない。 -/
Statement (P : Prop) : ¬ (P ↔ ¬ P) := by
  Hint (strict := true) "同値が成り立つと仮定し、矛盾を示します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "直前の定理により {P} の否定を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {P} := TextII.cantorNegOfIff {P} {h}`"
  have hn : ¬ P := TextII.cantorNegOfIff P h
  Hint (strict := true) "同値の逆方向から今度は {P} が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : {P} := {h}.mpr {hn}`"
  have hp : P := h.mpr hn
  Hint (strict := true) "否定の証明 {hn} に {hp} を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn} {hp}`"
  exact hn hp

NewTheorem TextII.cantorNegOfIff

Conclusion "
### 紙の証明
P から ¬P を得られるなら、P を仮定して矛盾するから ¬P が成り立つ。同値の逆向きを使うと今度は P が得られ、先ほどの ¬P と矛盾する。
"
