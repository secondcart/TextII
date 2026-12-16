import Game.Topics.Inference

World "Inference"
Level 13
Title "後件否定：対偶による推論"

Introduction "
後件否定（modus tollens）は P → Q と ¬ Q から ¬ P を導く推論です。ゴールは否定なので P を仮定し False を示します。一般の古典的背理法を使う必要はありません。
"

/-- 後件否定：対偶による推論。表示された命題を証明してください。 -/
Statement (P Q : Prop) (hpq : P → Q) (hnq : ¬ Q) : ¬ P := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hp` で P を仮定します。ゴールは False になります。"
  intro hp
  Hint "¬Q は Q → False です。 で Q を目標にします。"
  Hint (hidden := true) "¬Q は Q → False です。`apply {hnq}` で Q を目標にします。"
  apply hnq
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {hpq}` で Q を示すための P に戻ります。"
  apply hpq
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で証明完了です。"
  exact hp

Conclusion "
ゴールは ¬ P →（intro 後）False →（apply hnq 後）Q →（apply hpq 後）P と変化します。最後の P は仮定から得られます。前件肯定と否定の定義の組合せです。
"
