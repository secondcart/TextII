import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 33
Title "1 は正の偶数に属さない"

Introduction "正の自然数1を反例にします。"

/-- 1 は正の偶数に属さない。 -/
Statement : TextII.posOne ∉ TextII.positiveEvens := by
  Hint "1 が正の偶数だと仮定します。"
  intro h
  Hint "二倍する前の元と等式を得ます。"
  rcases h with ⟨n, hn⟩
  Hint "値を展開します。"
  change 1 = 2 * n.val at hn
  Hint "自然数の二倍が1になることはありません。"
  omega

NewDefinition TextII.posOne
NewTheorem TextII.doubleToEvensBijective

Conclusion "真部分集合であることを示す反例を得ました。"
