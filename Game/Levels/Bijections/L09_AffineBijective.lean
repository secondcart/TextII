import Game.Topics.Bijections

World "Bijections"
Level 9
Title "一次写像は全単射"

Introduction "
単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。
"

/-- 一次写像は全単射。 -/
Statement : Function.Bijective TextII.affine := by
  Hint (strict := true) "全単射は単射性と全射性の連言です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "第2問で証明した単射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.affineInjective`"
  exact TextII.affineInjective
  Hint (strict := true) "第4問で証明した全射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.affineSurjective`"
  exact TextII.affineSurjective

NewDefinition Function.Bijective
NewTheorem TextII.affineInjective TextII.affineSurjective TextII.surjIffRangeUniv TextII.squareNotInjective TextII.squareNotSurjective

Conclusion "
### 証明を振り返る
各 y の原像は、全射性から少なくとも一つ、単射性から高々一つです。したがって一次写像は全単射です。
"
