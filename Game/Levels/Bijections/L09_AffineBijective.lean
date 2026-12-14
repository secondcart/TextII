import Game.Topics.Bijections

World "Bijections"
Level 9
Title "一次写像は全単射"

Introduction "二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。"

/-- 一次写像は全単射。 -/
Statement : Function.Bijective TextII.affine := by
  Hint "全単射は単射性と全射性の連言です。"
  constructor
  Hint "第2問で証明した単射性を使います。"
  exact TextII.affineInjective
  Hint "第4問で証明した全射性を使います。"
  exact TextII.affineSurjective

NewDefinition Function.Bijective
NewTheorem TextII.affineInjective TextII.affineSurjective TextII.surjIffRangeUniv TextII.squareNotInjective TextII.squareNotSurjective

Conclusion "全単射性は単射性と全射性の両方を必要とします。"
