import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 5
Title "命題とその否定は同値にならない"

Introduction "
第4問で得た `¬ P` を、まだ使っていない同値の逆方向に渡すと、何が戻ってきますか。
"

/-- 命題とその否定は同値にならない。 -/
Statement (P : Prop) : ¬ (P ↔ ¬ P) := by
  Hint "否定したい同値を仮定して、二つの向きが使えるようにします。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第4問の結果を {h} に使って、まず {P} の否定に名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {P} := TextII.cantorNegOfIff {P} {h}`"
  have hn : ¬ P := TextII.cantorNegOfIff P h
  Hint (strict := true) "逆方向なら {hn} を受け取って、{P} を返せます。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : {P} := {h}.mpr {hn}`"
  have hp : P := h.mpr hn
  Hint "同じ命題の証明と否定がそろいました。{hn} に {hp} を渡しましょう。"
  Hint (hidden := true) "入力例　`exact {hn} {hp}`"
  exact hn hp

NewTheorem TextII.cantorNegOfIff

Conclusion "
### 紙の証明
`P ↔ ¬ P` を仮定します。`P` が成り立つと順方向から `¬ P` も得られて矛盾するので、`¬ P` が分かります。今度は逆方向から `P` が従い、得られたばかりの `¬ P` と矛盾します。`P` の真偽で場合分けしていないので、排中律は不要です。
"
