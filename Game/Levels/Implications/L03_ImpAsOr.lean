import Game.Topics.Implications

World "Implications"
Level 3
Title "含意を選言で表す"

Introduction "
命題 P → Q が偽なのは P が真かつ Q が偽のときだけです。¬ P ∨ Q が偽となるのも同じ場合です。今回は真理値表ではなく、順方向は P の真偽、逆方向は選言の分解で証明します。
"

/-- 含意を選言で表す。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  Hint "`constructor` で同値の二方向を示します。"
  constructor
  Hint "順方向です。`intro h` で P → Q を仮定します。"
  intro h
  Hint "`by_cases hp : P` で P と ¬ P の場合に分けます。"
  by_cases hp : P
  Hint "P が成り立つ場合です。`right` で Q を選びます。"
  right
  Hint "`apply {h}` によってゴール Q を P に戻します。"
  apply h
  Hint "`exact {hp}` で P を示します。"
  exact hp
  Hint "P が成り立たない場合です。`left` で ¬ P を選びます。"
  left
  Hint "`exact {hp}` で ¬ P を示します。"
  exact hp
  Hint "逆方向です。`intro h hp` で選言と P を仮定します。"
  intro h hp
  Hint "`rcases {h} with hnp | hq` で選言を分解します。"
  rcases h with hnp | hq
  Hint "¬ P の場合には P と矛盾します。`exfalso` を使います。"
  exfalso
  Hint "`apply {hnp}` でゴールを P にします。"
  apply hnp
  Hint "`exact {hp}` で矛盾を示します。"
  exact hp
  Hint "Q の場合は `exact {hq}` で終了します。"
  exact hq

Conclusion "
含意と選言を結び付けました。任意の P に対する順方向の `by_cases` は古典論理を利用します。逆方向は排中律なしで証明できます。この定理を TextII.impAsOr として再利用します。
"
