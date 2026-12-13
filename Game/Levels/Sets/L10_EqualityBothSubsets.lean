import Game.Topics.Sets

World "Sets"
Level 10
Title "命題6.2：等号と双方向の包含"

Introduction "
集合の等号を二つの包含関係に帰着させる重要命題です。順方向は等しい集合を置き換え、逆方向は外延性を利用します。
"

/-- 命題6.2：等号と双方向の包含。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  Hint "`constructor` で同値を分けます。"
  constructor
  Hint "`intro h` で等号を仮定します。"
  intro h
  Hint "`subst B` で B を A に置換します。"
  subst B
  Hint "`constructor` で二つの包含を分けます。"
  constructor
  Hint "`intro x hx` で任意の元を取ります。"
  intro x hx
  Hint "`exact {hx}` で同じ所属を示します。"
  exact hx
  Hint "もう一方も `intro x hx`。"
  intro x hx
  Hint "`exact {hx}`。"
  exact hx
  Hint "逆方向です。`intro h` で二つの包含を仮定します。"
  intro h
  Hint "`rcases {h} with ⟨hAB, hBA⟩` で分解します。"
  rcases h with ⟨hAB, hBA⟩
  Hint "`ext x` で所属の同値を示す問題に変えます。"
  ext x
  Hint "`constructor` で二つの含意を分けます。"
  constructor
  Hint "`intro hx` で A に属すると仮定します。"
  intro hx
  Hint "`exact {hAB} {hx}` で B への所属を得ます。"
  exact hAB hx
  Hint "`intro hx` で B に属すると仮定します。"
  intro hx
  Hint "`exact {hBA} {hx}` で A への所属を得ます。"
  exact hBA hx

Conclusion "
集合の等号は、すべての元について所属の同値を示すことで証明できます。この定理は後で再利用します。
"
