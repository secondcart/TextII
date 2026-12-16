import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 21
Title "例27.1：整数と偶数全体は同じ濃度"

Introduction "例27.1：整数と偶数全体は同じ濃度。定義と既習の定理を一つずつ使いましょう。"

/-- 例27.1：整数と偶数全体は同じ濃度。 -/
Statement : Function.Bijective TextII.evenDouble := by
  Hint "単射性と全射性を組み合わせます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "既に証明した単射性です。"
  Hint (hidden := true) "入力例：`exact TextII.evenDoubleInj`。変数名は画面に合わせてください。"
  exact TextII.evenDoubleInj
  Hint "既に証明した全射性です。"
  Hint (hidden := true) "入力例：`exact TextII.evenDoubleSurj`。変数名は画面に合わせてください。"
  exact TextII.evenDoubleSurj

NewTheorem TextII.evenDoubleSurj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 単射性と全射性を組み合わせます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 既に証明した単射性です。 Lean：`exact TextII.evenDoubleInj`\n3. 得られた証明を現在の結論に適用する。 既に証明した全射性です。 Lean：`exact TextII.evenDoubleSurj`"
