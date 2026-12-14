import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 32
Title "例17.7：正の自然数と正の偶数の全単射"

Introduction "前二問の単射性と全射性を組み合わせます。"

/-- 例17.7：正の自然数と正の偶数の全単射。 -/
Statement : Function.Bijective TextII.doubleToEvens := by
  Hint "二つの性質に分けます。"
  constructor
  Hint "単射性を利用します。"
  exact TextII.doubleEvensInjective
  Hint "全射性を利用します。"
  exact TextII.doubleEvensSurjective

NewTheorem TextII.doubleEvensSurjective

Conclusion "無限集合の真部分集合との全単射を構成しました。次に真部分集合であることを証明します。"
