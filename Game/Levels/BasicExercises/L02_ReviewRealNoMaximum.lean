import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 2
Title "実数には最大元がない"

Introduction "
どんな実数を指定されても、それより大きい実数を一つ返せますか。`∀` と `∃` の順に注目して、入力を使った選び方を考えましょう。
"

/-- 実数には最大元がない。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  Hint "先に相手が指定する実数を受け取ります。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "受け取った実数にどんな数を足せば、必ず大きくなりますか。"
  Hint (hidden := true) "入力例　`use {x} + 1`"
  use x + 1
  Hint "選んだ数と元の数の差が正であることを一次不等式として確かめます。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.reviewInterDiff

Conclusion "
### 紙の証明
任意の実数 `x` に対し、例えば `y = x + 1` と取ります。`y − x = 1 > 0` なので `x < y` です。どの実数にもそれより大きい実数があるため、実数全体には最大元がありません。
"
