import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 36
Title "実数平面から実数直線への単射"

Introduction "
三進級数の収束性と単射性は第20ワールドで既に証明しました。新たに仮定する必要はありません。
"

/-- 実数平面から実数直線への単射。 -/
Statement : Function.Injective TextII.planeToLine := by
  Hint (strict := true) "出力の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro p q h`"
  intro p q h
  Hint (strict := true) "比較列の組への写像の単射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.psiPairInj`"
  apply TextII.psiPairInj
  Hint (strict := true) "交互配置の単射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.interleaveInj`"
  apply TextII.interleaveInj
  Hint (strict := true) "第20ワールドの三進級数の単射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.ternaryInj`"
  apply TextII.ternaryInj
  Hint (strict := true) "合成写像の値の等号が仮定そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewDefinition TextII.planeToLine
NewTheorem TextII.psiPairInj

Conclusion "
### 証明を振り返る
二座標を比較列にし、交互に並べ、その一列を三進符号で実数に送ります。三つの操作はすべて単射なので、合成しても異なる点を区別できます。
"
