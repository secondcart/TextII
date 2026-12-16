import Game.Topics.Implications

World "Implications"
Level 5
Title "元の命題と対偶の同値"

Introduction "
P → Q の逆は Q → P、裏は ¬ P → ¬ Q、対偶は ¬ Q → ¬ P です。元と対偶は同値です。順方向では P から Q を得て矛盾を示し、逆方向は背理法を使います。
"

/-- 元の命題と対偶の同値。 -/
Statement (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  Hint (strict := true) "元の含意から対偶を導く向きと、対偶から元に戻す向きを分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "P ならば Q と、Q の否定を仮定します。さらに P が成立したらどうなるでしょうか？"
  Hint (hidden := true) (strict := true) "入力例　`intro h hnq hp`"
  intro h hnq hp
  Hint (strict := true) "Q が成り立つと否定に反します。まず Q を目標にします。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint (strict := true) "手元の含意を使って Q を示すには、P が必要です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "P は、P を否定するために最後に置いた仮定です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "逆向きです。対偶と P が分かっているとして、Q を導きましょう。"
  Hint (hidden := true) (strict := true) "入力例　`intro h hp`"
  intro h hp
  Hint (strict := true) "対偶に渡す条件を作るため、Q が偽だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hnq`"
  by_contra hnq
  Hint (strict := true) "対偶に Q の否定を渡して得た P の否定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h} {hnq}`"
  apply h hnq
  Hint (strict := true) "前提 P がすでにあるので、その否定と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

NewTactic by_contra

Conclusion "
### 紙の証明
順方向は古典論理なしで証明できます。逆方向では任意の命題 Q に対する古典的背理法を使いました。`exfalso` と異なり、`by_contra` は結論の否定を仮定します。定理 TextII.contraIff を後で使います。
"
