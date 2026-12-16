import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 29
Title "比較条件が真ならビットは1"

Introduction "
有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

ここでは true が数学の1に対応します。
"

/-- 比較条件が真ならビットは1。 -/
Statement (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  Hint (strict := true) "比較条件が真であることを使って if を整理します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.psi, {h}]`"
  simp [TextII.psi, h]

NewTheorem TextII.psiBitFalse

Conclusion "
### 証明を振り返る
第 n 番の有理数が x より小さいときは true を記録します。true の位置を集めると x より小さい有理数の番号が分かります。
"
