import Game.Topics.Connectives

World "Connectives"
Level 7
Title "De Morganの法則：連言の否定"

Introduction "
「両方が成り立つわけではない」は「少なくとも一方が成り立たない」と同値です。順方向では P の真偽で場合分けし、逆方向では与えられた選言を場合分けします。複数ゴールは Typewriter で先頭から順に解きます。
"

/-- De Morganの法則：連言の否定。表示された命題を証明してください。 -/
Statement (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で同値の二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で ¬ (P ∧ Q) を仮定します。"
  intro h
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "`by_cases hp : P` で P の真偽を分けます。"
  by_cases hp : P
  Hint "P が成り立つので、右側の ¬ Q を  で選びます。"
  Hint (hidden := true) "P が成り立つので、右側の ¬ Q を `right` で選びます。"
  right
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hq` で Q を仮定します。"
  intro hq
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {h}` でゴールを P ∧ Q にします。"
  apply h
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で P と Q に分けます。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で P を示します。"
  exact hp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hq}` で Q を示します。"
  exact hq
  Hint "P が成り立たない場合に移りました。 で ¬ P を選びます。"
  Hint (hidden := true) "P が成り立たない場合に移りました。`left` で ¬ P を選びます。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で示します。"
  exact hp
  Hint "逆方向です。 で ¬ P ∨ ¬ Q と P ∧ Q を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h hpq` で ¬ P ∨ ¬ Q と P ∧ Q を仮定します。"
  intro h hpq
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hpq} with ⟨hp, hq⟩` で連言を分解します。"
  rcases hpq with ⟨hp, hq⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with hnp | hnq` で選言の場合分けをします。"
  rcases h with hnp | hnq
  Hint "¬ P の場合です。 で P をゴールにします。"
  Hint (hidden := true) "¬ P の場合です。`apply {hnp}` で P をゴールにします。"
  apply hnp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で矛盾を示します。"
  exact hp
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "¬ Q の場合です。`apply {hnq}` を使います。"
  apply hnq
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hq}` で矛盾を示します。"
  exact hq



Conclusion "
連言を否定すると選言になります。順方向は任意の P についての古典的場合分けを用いました。逆方向は排中律を使わず証明できます。この証明と同じ内容の定理 `TextII.deMorganAnd` を後の応用問題で使います。
"
