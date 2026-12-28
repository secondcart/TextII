import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 3
Title "対角線から外れる点"

Introduction "
第2問の二点から、第1問のように成分を取り替えた点を作ると、対角線上に残りますか。
"

/-- 対角線から外れる点。 -/
Statement : (false,true) ∉ TextII.diagonalTwo := by
  Hint "`(false, true)` を `TextII.diagonalTwo` の二点と比べてみましょう。それぞれどの成分が違いますか。"
  Hint (hidden := true) "入力例　`simp [TextII.diagonalTwo]`"
  simp [TextII.diagonalTwo]

NewTheorem TextII.diagonalTwoMembers

Conclusion "
### 証明を振り返る
`(false, true)` は一方の点とは第二成分が、もう一方の点とは第一成分が異なるので、対角集合に入りません。
"
