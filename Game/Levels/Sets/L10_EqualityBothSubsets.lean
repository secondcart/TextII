import Game.Topics.Sets

World "Sets"
Level 10
Title "命題6.2：等号と双方向の包含"

Introduction "
集合の等号を二つの包含関係に帰着させる重要命題です。順方向は等しい集合を置き換え、逆方向は外延性を利用します。
"

/-- 命題6.2：等号と双方向の包含。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で同値を分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で等号を仮定します。"
  intro h
  Hint "等しい対象を置き換える。"
  Hint (hidden := true) "`subst B` で B を A に置換します。"
  subst B
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの包含を分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で任意の元を取ります。"
  intro x hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hx}` で同じ所属を示します。"
  exact hx
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "もう一方も `intro x hx`。"
  intro x hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hx}`。"
  exact hx
  Hint "逆方向です。 で二つの包含を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h` で二つの包含を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hAB, hBA⟩` で分解します。"
  rcases h with ⟨hAB, hBA⟩
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属の同値を示す問題に変えます。"
  ext x
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの含意を分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hx` で A に属すると仮定します。"
  intro hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hAB} {hx}` で B への所属を得ます。"
  exact hAB hx
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hx` で B に属すると仮定します。"
  intro hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hBA} {hx}` で A への所属を得ます。"
  exact hBA hx

Conclusion "
集合の等号は、すべての元について所属の同値を示すことで証明できます。この定理は後で再利用します。
"
