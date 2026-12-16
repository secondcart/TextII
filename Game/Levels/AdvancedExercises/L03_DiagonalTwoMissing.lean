import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 3
Title "対角集合に交差する点はない"

Introduction "
直積に二点が入っていれば、その第一成分と第二成分を取り替えた点も入ります。この性質を持たない集合を探すと全射性の反例が得られます。

直積なら存在するはずの交差点を調べます。
"

/-- 対角集合に交差する点はない。 -/
Statement : (false,true) ∉ TextII.diagonalTwo := by
  Hint (strict := true) "二点のどちらとも一致しないことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.diagonalTwo]`"
  simp [TextII.diagonalTwo]

NewTheorem TextII.diagonalTwoMembers

Conclusion "
### 証明を振り返る
(false, true) では成分が一致しないので、対角集合に入りません。直積なら可能な成分の組み替えが、対角集合では失敗します。
"
