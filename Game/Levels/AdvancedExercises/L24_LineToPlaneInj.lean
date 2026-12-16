import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 24
Title "実数直線から実数平面への単射"

Introduction "まず簡単な方向の単射を構成します。"

/-- 実数直線から実数平面への単射。 -/
Statement : Function.Injective TextII.lineToPlane := by
  Hint "二つの出力の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro x y h`。変数名は画面に合わせてください。"
  intro x y h
  Hint "第一成分の等号から元の実数の等号が従います。"
  Hint (hidden := true) "入力例：`exact congrArg (fun p : ℝ × ℝ => p.1) h`。変数名は画面に合わせてください。"
  exact congrArg (fun p : ℝ × ℝ => p.1) h

NewDefinition TextII.lineToPlane
NewTheorem TextII.finiteSubsetsCountable

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの出力の等号を仮定します。 Lean：`intro x y h`\n2. 得られた証明を現在の結論に適用する。 第一成分の等号から元の実数の等号が従います。 Lean：`exact congrArg (fun p : ℝ × ℝ => p.1) h`"
