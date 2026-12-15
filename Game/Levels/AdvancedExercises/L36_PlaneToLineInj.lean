import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 36
Title "実数平面から実数直線への単射"

Introduction "三進級数の収束性と単射性は第20ワールドで既に証明しました。新たに仮定する必要はありません。"

/-- 実数平面から実数直線への単射。 -/
Statement : Function.Injective TextII.planeToLine := by
  Hint "出力の等号を仮定します。"
  intro p q h
  Hint "比較列の組への写像の単射性を使います。"
  apply TextII.psiPairInj
  Hint "交互配置の単射性を使います。"
  apply TextII.interleaveInj
  Hint "第20ワールドの三進級数の単射性を使います。"
  apply TextII.ternaryInj
  Hint "合成写像の値の等号が仮定そのものです。"
  exact h

NewDefinition TextII.planeToLine
NewTheorem TextII.psiPairInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
