import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 36
Title "演習28.11-B：符号反転は全単射"

Introduction "一つ前の問題の逆写像の性質で構成した Equiv を利用します。"

/-- 演習28.11-B：符号反転は全単射。 -/
Statement : Function.Bijective TextII.negEquiv := by
  Hint "単射性と全射性を取り出します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "単射性です。"
  Hint (hidden := true) "入力例：`exact TextII.negEquiv.injective`。変数名は画面に合わせてください。"
  exact TextII.negEquiv.injective
  Hint "全射性です。"
  Hint (hidden := true) "入力例：`exact TextII.negEquiv.surjective`。変数名は画面に合わせてください。"
  exact TextII.negEquiv.surjective

NewDefinition TextII.negEquiv
NewTheorem TextII.negInv

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 単射性と全射性を取り出します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 単射性です。 Lean：`exact TextII.negEquiv.injective`\n3. 得られた証明を現在の結論に適用する。 全射性です。 Lean：`exact TextII.negEquiv.surjective`"
