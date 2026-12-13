import Game.Topics.Connectives

World "Connectives"
Level 7
Title "De Morganの法則：連言の否定"

Introduction "
「両方が成り立つわけではない」は「少なくとも一方が成り立たない」と同値です。順方向では P の真偽で場合分けし、逆方向では与えられた選言を場合分けします。複数ゴールは Typewriter で先頭から順に解きます。
"

/-- De Morganの法則：連言の否定。表示された命題を証明してください。 -/
Statement (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  Hint "`constructor` で同値の二方向に分けます。"
  constructor
  Hint "`intro h` で ¬ (P ∧ Q) を仮定します。"
  intro h
  Hint "`by_cases hp : P` で P の真偽を分けます。"
  by_cases hp : P
  Hint "P が成り立つので、右側の ¬ Q を `right` で選びます。"
  right
  Hint "`intro hq` で Q を仮定します。"
  intro hq
  Hint "`apply {h}` でゴールを P ∧ Q にします。"
  apply h
  Hint "`constructor` で P と Q に分けます。"
  constructor
  Hint "`exact {hp}` で P を示します。"
  exact hp
  Hint "`exact {hq}` で Q を示します。"
  exact hq
  Hint "P が成り立たない場合に移りました。`left` で ¬ P を選びます。"
  left
  Hint "`exact {hp}` で示します。"
  exact hp
  Hint "逆方向です。`intro h hpq` で ¬ P ∨ ¬ Q と P ∧ Q を仮定します。"
  intro h hpq
  Hint "`rcases {hpq} with ⟨hp, hq⟩` で連言を分解します。"
  rcases hpq with ⟨hp, hq⟩
  Hint "`rcases {h} with hnp | hnq` で選言の場合分けをします。"
  rcases h with hnp | hnq
  Hint "¬ P の場合です。`apply {hnp}` で P をゴールにします。"
  apply hnp
  Hint "`exact {hp}` で矛盾を示します。"
  exact hp
  Hint "¬ Q の場合です。`apply {hnq}` を使います。"
  apply hnq
  Hint "`exact {hq}` で矛盾を示します。"
  exact hq



Conclusion "
連言を否定すると選言になります。順方向は任意の P についての古典的場合分けを用いました。逆方向は排中律を使わず証明できます。この証明と同じ内容の定理 `TextII.deMorganAnd` を後の応用問題で使います。
"
