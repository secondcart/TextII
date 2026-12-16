import Game.Topics.Implications

World "Implications"
Level 5
Title "元の命題と対偶の同値"

Introduction "
P → Q の逆は Q → P、裏は ¬ P → ¬ Q、対偶は ¬ Q → ¬ P です。元と対偶は同値です。順方向では P から Q を得て矛盾を示し、逆方向は背理法を使います。
"

/-- 元の命題と対偶の同値。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で順方向と逆方向を分けます。"
  constructor
  Hint "順方向です。 で P → Q、¬ Q、P を仮定します。"
  Hint (hidden := true) "順方向です。`intro h hnq hp` で P → Q、¬ Q、P を仮定します。"
  intro h hnq hp
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {hnq}` でゴール False を Q にします。"
  apply hnq
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {h}` でゴール Q を P に戻します。"
  apply h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で示します。"
  exact hp
  Hint "逆方向です。 で対偶と P を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h hp` で対偶と P を仮定します。"
  intro h hp
  Hint "ゴール Q に対して  を使い、¬ Q を仮定します。"
  Hint (hidden := true) "ゴール Q に対して `by_contra hnq` を使い、¬ Q を仮定します。"
  by_contra hnq
  Hint "は ¬ P の証明です。 でゴールを P にします。"
  Hint (hidden := true) "`{h} {hnq}` は ¬ P の証明です。`apply {h} {hnq}` でゴールを P にします。"
  apply h hnq
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で矛盾を示します。"
  exact hp

NewTactic by_contra

Conclusion "
順方向は古典論理なしで証明できます。逆方向では任意の命題 Q に対する古典的背理法を使いました。`exfalso` と異なり、`by_contra` は結論の否定を仮定します。定理 TextII.contraIff を後で使います。
"
