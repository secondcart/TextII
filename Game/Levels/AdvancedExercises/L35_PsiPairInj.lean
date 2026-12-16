import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 35
Title "二つの実数を比較列の組へ送る単射"

Introduction "各成分の単射性から直積上の写像の単射性を得ます。"

/-- 二つの実数を比較列の組へ送る単射。 -/
Statement : Function.Injective TextII.psiPair := by
  Hint "二つの出力が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro p q h`。変数名は画面に合わせてください。"
  intro p q h
  Hint "二成分に分けます。"
  Hint (hidden := true) "入力例：`apply Prod.ext`。変数名は画面に合わせてください。"
  apply Prod.ext
  Hint "第一成分について psi の単射性を適用します。"
  Hint (hidden := true) "入力例：`apply TextII.psiInj`。変数名は画面に合わせてください。"
  apply TextII.psiInj
  Hint "出力の第一成分の等号を取ります。"
  Hint (hidden := true) "入力例：`exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h`。変数名は画面に合わせてください。"
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h
  Hint "第二成分も psi の単射性を適用します。"
  Hint (hidden := true) "入力例：`apply TextII.psiInj`。変数名は画面に合わせてください。"
  apply TextII.psiInj
  Hint "出力の第二成分の等号を取ります。"
  Hint (hidden := true) "入力例：`exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h`。変数名は画面に合わせてください。"
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h

NewDefinition TextII.psiPair
NewTheorem TextII.interleaveInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの出力が等しいと仮定します。 Lean：`intro p q h`\n2. 結論を導く定理の前提を新たな目標とする。 二成分に分けます。 Lean：`apply Prod.ext`\n3. 結論を導く定理の前提を新たな目標とする。 第一成分について psi の単射性を適用します。 Lean：`apply TextII.psiInj`\n4. 得られた証明を現在の結論に適用する。 出力の第一成分の等号を取ります。 Lean：`exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h`\n5. 結論を導く定理の前提を新たな目標とする。 第二成分も psi の単射性を適用します。 Lean：`apply TextII.psiInj`\n6. 得られた証明を現在の結論に適用する。 出力の第二成分の等号を取ります。 Lean：`exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h`"
