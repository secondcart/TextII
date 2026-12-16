import Game.Topics.Inference

World "Inference"
Level 13
Title "後件否定：対偶による推論"

Introduction "
後件否定（modus tollens）は P → Q と ¬ Q から ¬ P を導く推論です。ゴールは否定なので P を仮定し False を示します。一般の古典的背理法を使う必要はありません。
"

/-- 後件否定：対偶による推論。 -/
Statement (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  Hint (strict := true) "P が偽であることを示したいので、逆に P が成立すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hp`"
  intro hp
  Hint (strict := true) "Q が成立すれば与えられた否定と矛盾します。目標を Q に変えます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint (strict := true) "Q を得るには、手元の含意の前提 P を示せば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hpq}`"
  apply hpq
  Hint (strict := true) "否定の証明を始めたときに仮定した P が使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

Conclusion "
### 証明を振り返る
P が成立すれば Q が従うはずですが、Q は否定されています。したがって P は成り立ちません。これは含意を対偶の向きに使う推論です。
"
