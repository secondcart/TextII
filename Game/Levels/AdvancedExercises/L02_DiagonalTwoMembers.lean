import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 2
Title "対角二点の所属"

Introduction "
直積に二点が入っていれば、その第一成分と第二成分を取り替えた点も入ります。この性質を持たない集合を探すと全射性の反例が得られます。

false は0、true は1に対応します。
"

/-- 対角二点の所属。 -/
Statement : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  Hint (strict := true) "対角集合の定義を展開して所属条件を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.diagonalTwo]`"
  simp [TextII.diagonalTwo]

NewDefinition TextII.diagonalTwo
NewTheorem TextII.productCross

Conclusion "
### 証明を振り返る
二つの成分が一致するという条件は (false, false) でも (true, true) でも満たされます。両方が対角集合に入ります。
"
