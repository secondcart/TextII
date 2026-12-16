import Game.Topics.Bijections

World "Bijections"
Level 31
Title "補充：非負実数上の平方は全単射"

Introduction "二つの性質を組み合わせて、非負実数上の平方写像が全単射であることを示します。"

/-- 補充：非負実数上の平方は全単射。 -/
Statement : Function.Bijective TextII.squareOnNonneg := by
  Hint "単射性と全射性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "既に証明した単射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.squareOnNonnegInjective`。変数名は画面に合わせてください。"
  exact TextII.squareOnNonnegInjective
  Hint "既に証明した全射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.squareOnNonnegSurjective`。変数名は画面に合わせてください。"
  exact TextII.squareOnNonnegSurjective

NewTheorem TextII.squareOnNonnegInjective TextII.squareOnNonnegSurjective

Conclusion "平方根はこの全単射の逆写像です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 単射性と全射性に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 既に証明した単射性を使います。 Lean：`exact TextII.squareOnNonnegInjective`\n3. 得られた証明を現在の結論に適用する。 既に証明した全射性を使います。 Lean：`exact TextII.squareOnNonnegSurjective`"
