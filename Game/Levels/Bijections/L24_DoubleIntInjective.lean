import Game.Topics.Bijections

World "Bijections"
Level 24
Title "演習14.4(1)-A：整数の二倍は単射"

Introduction "doubleInt は整数から整数への写像 n ↦ 2n です。"

/-- 演習14.4(1)-A：整数の二倍は単射。 -/
Statement : Function.Injective TextII.doubleInt := by
  Hint "二つの整数と二倍した値の等号を導入します。"
  intro a b hab
  Hint "整数上の二倍写像の定義を展開します。"
  change 2 * a = 2 * b at hab
  Hint "整数の線形等式から a = b を導きます。"
  omega

NewDefinition TextII.doubleInt

Conclusion "整数上でも二倍写像は単射です。"
