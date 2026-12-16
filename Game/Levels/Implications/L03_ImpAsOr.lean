import Game.Topics.Implications

World "Implications"
Level 3
Title "含意を選言で表す"

Introduction "
命題 P → Q が偽なのは P が真かつ Q が偽のときだけです。¬ P ∨ Q が偽となるのも同じ場合です。今回は真理値表ではなく、順方向は P の真偽、逆方向は選言の分解で証明します。
"

/-- 含意を選言で表す。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で同値の二方向を示します。"
  constructor
  Hint "順方向です。 で P → Q を仮定します。"
  Hint (hidden := true) "順方向です。`intro h` で P → Q を仮定します。"
  intro h
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "`by_cases hp : P` で P と ¬ P の場合に分けます。"
  by_cases hp : P
  Hint "P が成り立つ場合です。 で Q を選びます。"
  Hint (hidden := true) "P が成り立つ場合です。`right` で Q を選びます。"
  right
  Hint "によってゴール Q を P に戻します。"
  Hint (hidden := true) "`apply {h}` によってゴール Q を P に戻します。"
  apply h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で P を示します。"
  exact hp
  Hint "P が成り立たない場合です。 で ¬ P を選びます。"
  Hint (hidden := true) "P が成り立たない場合です。`left` で ¬ P を選びます。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で ¬ P を示します。"
  exact hp
  Hint "逆方向です。 で選言と P を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h hp` で選言と P を仮定します。"
  intro h hp
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with hnp | hq` で選言を分解します。"
  rcases h with hnp | hq
  Hint "¬ P の場合には P と矛盾します。 を使います。"
  Hint (hidden := true) "¬ P の場合には P と矛盾します。`exfalso` を使います。"
  exfalso
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {hnp}` でゴールを P にします。"
  apply hnp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で矛盾を示します。"
  exact hp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "Q の場合は `exact {hq}` で終了します。"
  exact hq

Conclusion "
含意と選言を結び付けました。任意の P に対する順方向の `by_cases` は古典論理を利用します。逆方向は排中律なしで証明できます。この定理を TextII.impAsOr として再利用します。
"
