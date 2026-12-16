import Game.Topics.Bijections

World "Bijections"
Level 9
Title "一次写像は全単射"

Introduction "二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。"

/-- 一次写像は全単射。 -/
Statement : Function.Bijective TextII.affine := by
  Hint "全単射は単射性と全射性の連言です。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "第2問で証明した単射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.affineInjective`。変数名は画面に合わせてください。"
  exact TextII.affineInjective
  Hint "第4問で証明した全射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.affineSurjective`。変数名は画面に合わせてください。"
  exact TextII.affineSurjective

NewDefinition Function.Bijective
NewTheorem TextII.affineInjective TextII.affineSurjective TextII.surjIffRangeUniv TextII.squareNotInjective TextII.squareNotSurjective

Conclusion "全単射性は単射性と全射性の両方を必要とします。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 全単射は単射性と全射性の連言です。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 第2問で証明した単射性を使います。 Lean：`exact TextII.affineInjective`\n3. 得られた証明を現在の結論に適用する。 第4問で証明した全射性を使います。 Lean：`exact TextII.affineSurjective`"
