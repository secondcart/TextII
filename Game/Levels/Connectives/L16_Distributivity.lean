import Game.Topics.Connectives

World "Connectives"
Level 16
Title "演習2.5：分配法則"

Introduction "
命題変数が三つなので、真理値表は8行あります。まず紙で P,Q,R の真偽を8通り並べ、左右の真理値が一致することを確かめましょう（紙の課題はクリア判定外）。Leanでは連言・選言の構造を利用した証明を行います。
"

/-- 演習2.5：分配法則。表示された命題を証明してください。 -/
Statement (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向：`intro h` とします。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hp, hqr⟩` で P と選言を取り出します。"
  rcases h with ⟨hp, hqr⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hqr} with hq | hr` で場合分けします。"
  rcases hqr with hq | hr
  Hint "Q の場合は  で P ∧ Q を選びます。"
  Hint (hidden := true) "Q の場合は `left` で P ∧ Q を選びます。"
  left
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で P と Q に分けます。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で P を示します。"
  exact hp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hq}` で Q を示します。"
  exact hq
  Hint "R の場合は  で P ∧ R を選びます。"
  Hint (hidden := true) "R の場合は `right` で P ∧ R を選びます。"
  right
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で P と R に分けます。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で P を示します。"
  exact hp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hr}` で R を示します。"
  exact hr
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向：`intro h` とします。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with hpq | hpr` で選言の場合分けを行います。"
  rcases h with hpq | hpr
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hpq} with ⟨hp, hq⟩` で分解します。"
  rcases hpq with ⟨hp, hq⟩
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で P と Q ∨ R に分けます。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で P を示します。"
  exact hp
  Hint "選言の左側を示す。"
  Hint (hidden := true) "`left` で Q を選びます。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hq}` で Q を示します。"
  exact hq
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "残りの場合：`rcases {hpr} with ⟨hp, hr⟩` とします。"
  rcases hpr with ⟨hp, hr⟩
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で連言を分けます。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で P を示します。"
  exact hp
  Hint "選言の右側を示す。"
  Hint (hidden := true) "`right` で R を選びます。"
  right
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hr}` で R を示します。"
  exact hr



Conclusion "
分配法則を両方向から証明できました。紙の真理値表の左右は、真真真・真真偽・真偽真の3行で真、それ以外の5行では偽です。真理値表による証明と、論理記号の構造に基づく証明を比較してください。
"
