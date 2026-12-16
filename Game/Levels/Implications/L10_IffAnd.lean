import Game.Topics.Implications

World "Implications"
Level 10
Title "同値と双方向の含意"

Introduction "
同値 P ↔ Q は、P → Q と Q → P の両方が成り立つことです。両方偽でも同値は真になります。教科書では結合記号と論理式全体の同値性を区別しますが、Leanでは任意の P,Q について ↔ を証明します。
"

/-- 同値と双方向の含意。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "外側の同値を `constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で P ↔ Q を仮定します。"
  intro h
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "連言を `constructor` で二つのゴールに分けます。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h}.mp` で順方向を取り出します。"
  exact h.mp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h}.mpr` で逆方向を取り出します。"
  exact h.mpr
  Hint "逆方向です。 で二つの含意の連言を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h` で二つの含意の連言を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hpq, hqp⟩` で二つの含意を取り出します。"
  rcases h with ⟨hpq, hqp⟩
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で P ↔ Q を二方向に分けます。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hpq}` で P → Q を示します。"
  exact hpq
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hqp}` で Q → P を示します。"
  exact hqp

Conclusion "
同値を組み立てるには constructor、同値から方向を取り出すには mp と mpr を使えます。この命題は古典論理を必要としません。
"
