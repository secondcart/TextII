import Game.Topics.Bijections

World "Bijections"
Level 31
Title "補充：非負実数上の平方は全単射"

Introduction "二つの性質を組み合わせて、非負実数上の平方写像が全単射であることを示します。"

/-- 補充：非負実数上の平方は全単射。 -/
Statement : Function.Bijective TextII.squareOnNonneg := by
  Hint "単射性と全射性に分けます。"
  constructor
  Hint "既に証明した単射性を使います。"
  exact TextII.squareOnNonnegInjective
  Hint "既に証明した全射性を使います。"
  exact TextII.squareOnNonnegSurjective

NewTheorem TextII.squareOnNonnegInjective TextII.squareOnNonnegSurjective

Conclusion "平方根はこの全単射の逆写像です。"
