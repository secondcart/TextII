import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 32
Title "例17.7：正の自然数と正の偶数の全単射"

Introduction "前二問の単射性と全射性を組み合わせます。"

/-- 例17.7：正の自然数と正の偶数の全単射。 -/
Statement : Function.Bijective TextII.doubleToEvens := by
  Hint "二つの性質に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "単射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.doubleEvensInjective`。変数名は画面に合わせてください。"
  exact TextII.doubleEvensInjective
  Hint "全射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.doubleEvensSurjective`。変数名は画面に合わせてください。"
  exact TextII.doubleEvensSurjective

NewTheorem TextII.doubleEvensSurjective

Conclusion "無限集合の真部分集合との全単射を構成しました。次に真部分集合であることを証明します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二つの性質に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 単射性を利用します。 Lean：`exact TextII.doubleEvensInjective`\n3. 得られた証明を現在の結論に適用する。 全射性を利用します。 Lean：`exact TextII.doubleEvensSurjective`"
