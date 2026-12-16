import Game.Topics.Connectives

World "Connectives"
Level 2
Title "命題関数と連言"

Introduction "
`TextII.inside x` は `x > 0 ∧ x < 1` と定義した命題関数です。第1回で学んだ命題関数を、連言と組み合わせます。両方の不等式が仮定にあります。
"

/-- 命題関数と連言。表示された命題を証明してください。 -/
Statement (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  Hint "定義を展開する。"
  Hint (hidden := true) "`unfold TextII.inside` で定義を展開します。"
  unfold TextII.inside
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの不等式に分けます。"
  constructor
  Hint "最初のゴールは x > 0 です。 とします。"
  Hint (hidden := true) "最初のゴールは x > 0 です。`exact {h₀}` とします。"
  exact h₀
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "次は x < 1 です。`exact {h₁}` とします。"
  exact h₁

NewDefinition TextII.inside

Conclusion "
連言を証明するには両方を示します。`constructor` の後は先頭のゴールから順に処理します。
"
