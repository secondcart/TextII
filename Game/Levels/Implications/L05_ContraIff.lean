import Game.Topics.Implications

World "Implications"
Level 5
Title "元の命題と対偶の同値"

Introduction "
`P → Q` の逆は `Q → P`、裏は `¬ P → ¬ Q`、対偶は `¬ Q → ¬ P` です。ここでは元の含意と対偶が同値であることを示します。

順方向では `P` から `Q` を得て矛盾を示します。逆方向では `by_contra hnq` で結論 `Q` の否定を仮定し、背理法を使います。
"

/-- 元の命題と対偶の同値。 -/
Statement (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  Hint "元の含意から対偶を導く向きと、対偶から元に戻す向きを分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "P ならば Q と、Q の否定を仮定します。さらに P が成立したらどうなるでしょうか？"
  Hint (hidden := true) "入力例　`intro h hnq hp`"
  intro h hnq hp
  Hint "Q が成り立つと否定に反します。まず Q を目標にします。"
  Hint (hidden := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint "手元の含意を使って Q を示すには、P が必要です。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "P は、P を否定するために最後に置いた仮定です。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "逆向きです。対偶と P が分かっているとして、Q を導きましょう。"
  Hint (hidden := true) "入力例　`intro h hp`"
  intro h hp
  Hint "対偶に渡す条件を作るため、Q が偽だと仮定します。"
  Hint (hidden := true) "入力例　`by_contra hnq`"
  by_contra hnq
  Hint "対偶に Q の否定を渡して得た P の否定を使います。"
  Hint (hidden := true) "入力例　`apply {h} {hnq}`"
  apply h hnq
  Hint "前提 P がすでにあるので、その否定と矛盾します。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp

NewTactic by_contra

Conclusion "
### 紙の証明
`P → Q` と `¬ Q` を仮定します。もし `P` なら `Q` が従い、`¬ Q` と矛盾します。よって `¬ P` です。この向きでは古典論理を使いません。

逆に `¬ Q → ¬ P` と `P` を仮定します。もし `¬ Q` なら `¬ P` が従い、`P` と矛盾します。古典的背理法により `Q` が得られます。`exfalso` はゴールを `False` に変えます。`by_contra` ではさらに結論の否定が仮定に加わります。
"
