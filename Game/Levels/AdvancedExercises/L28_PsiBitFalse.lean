import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 28
Title "比較条件が偽ならビットは0"

Introduction "
有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

ここでは false が数学の0に対応します。
"

/-- 比較条件が偽ならビットは0。 -/
Statement (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  Hint (strict := true) "比較条件が偽であることを使って if を整理します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.psi, {h}]`"
  simp [TextII.psi, h]

NewDefinition TextII.psi
NewTheorem TextII.ratIndexBetween

Conclusion "
### 証明を振り返る
第 n 番の有理数が x より小さくなければ比較結果は false です。x とその有理数が等しい場合もこちらに入ります。
"
