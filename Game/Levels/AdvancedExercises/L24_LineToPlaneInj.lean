import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 24
Title "実数直線から実数平面への単射"

Introduction "まず簡単な方向の単射を構成します。"

/-- 実数直線から実数平面への単射。 -/
Statement : Function.Injective TextII.lineToPlane := by
  Hint "二つの出力の等号を仮定します。"
  intro x y h
  Hint "第一成分の等号から元の実数の等号が従います。"
  exact congrArg (fun p : ℝ × ℝ => p.1) h

NewDefinition TextII.lineToPlane
NewTheorem TextII.finiteSubsetsCountable

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
