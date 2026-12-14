import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 36
Title "正の自然数全体は無限である"

Introduction "正の偶数の真部分集合性と、二倍する写像の単射性を利用します。"

/-- 正の自然数全体は無限である。 -/
Statement : Infinite TextII.PosNat := by
  Hint "既に得られた真部分集合性と単射性から無限性を証明します。"
  exact Infinite.of_injective_to_set TextII.evensProper TextII.doubleToEvensBijective.1

NewTheorem TextII.dedekindInfinite

Conclusion "有限集合にはない性質が現れました。"
