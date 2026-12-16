import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 24
Title "実数直線から実数平面への単射"

Introduction "
有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

まず簡単な方向の単射を構成します。
"

/-- 実数直線から実数平面への単射。 -/
Statement : Function.Injective TextII.lineToPlane := by
  Hint (strict := true) "二つの出力の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y h`"
  intro x y h
  Hint (strict := true) "第一成分の等号から元の実数の等号が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun p : ℝ × ℝ => p.1) {h}`"
  exact congrArg (fun p : ℝ × ℝ => p.1) h

NewDefinition TextII.lineToPlane
NewTheorem TextII.finiteSubsetsCountable

Conclusion "
### 証明を振り返る
実数 x を平面の点 (x, 0) に送ります。第一成分から x をそのまま読めるため、この写像は単射です。
"
