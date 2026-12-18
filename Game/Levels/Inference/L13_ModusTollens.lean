import Game.Topics.Inference

World "Inference"
Level 13
Title "後件否定：対偶による推論"

Introduction "
後件否定（modus tollens）は P → Q と ¬ Q から ¬ P を導く推論です。ゴールは否定なので P を仮定し `False` を示します。一般の古典的背理法を使う必要はありません。
"

/-- 後件否定：対偶による推論。 -/
Statement (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  Hint "P が偽であることを示したいので、逆に P が成立すると仮定します。"
  Hint (hidden := true) "入力例　`intro hp`"
  intro hp
  Hint "Q が成立すれば与えられた否定と矛盾します。目標を Q に変えます。"
  Hint (hidden := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint "Q を得るには、手元の含意の前提 P を示せば十分です。"
  Hint (hidden := true) "入力例　`apply {hpq}`"
  apply hpq
  Hint "否定の証明を始めたときに仮定した P が使えます。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp

Conclusion "
### 証明を振り返る
`P` が成り立てば `P → Q` から `Q` が従うはずですが、`¬ Q` に反します。したがって `¬ P` です。否定の定義に従って `P` を仮定し矛盾を導いたので、排中律は使いません。
"
