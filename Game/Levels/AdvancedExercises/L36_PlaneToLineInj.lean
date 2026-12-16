import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 36
Title "実数平面から実数直線への単射"

Introduction "三進級数の収束性と単射性は第20ワールドで既に証明しました。新たに仮定する必要はありません。"

/-- 実数平面から実数直線への単射。 -/
Statement : Function.Injective TextII.planeToLine := by
  Hint "出力の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro p q h`。変数名は画面に合わせてください。"
  intro p q h
  Hint "比較列の組への写像の単射性を使います。"
  Hint (hidden := true) "入力例：`apply TextII.psiPairInj`。変数名は画面に合わせてください。"
  apply TextII.psiPairInj
  Hint "交互配置の単射性を使います。"
  Hint (hidden := true) "入力例：`apply TextII.interleaveInj`。変数名は画面に合わせてください。"
  apply TextII.interleaveInj
  Hint "第20ワールドの三進級数の単射性を使います。"
  Hint (hidden := true) "入力例：`apply TextII.ternaryInj`。変数名は画面に合わせてください。"
  apply TextII.ternaryInj
  Hint "合成写像の値の等号が仮定そのものです。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewDefinition TextII.planeToLine
NewTheorem TextII.psiPairInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 出力の等号を仮定します。 Lean：`intro p q h`\n2. 結論を導く定理の前提を新たな目標とする。 比較列の組への写像の単射性を使います。 Lean：`apply TextII.psiPairInj`\n3. 結論を導く定理の前提を新たな目標とする。 交互配置の単射性を使います。 Lean：`apply TextII.interleaveInj`\n4. 結論を導く定理の前提を新たな目標とする。 第20ワールドの三進級数の単射性を使います。 Lean：`apply TextII.ternaryInj`\n5. 得られた証明を現在の結論に適用する。 合成写像の値の等号が仮定そのものです。 Lean：`exact h`"
