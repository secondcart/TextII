import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 2
Title "実数には最大元がない"

Introduction "
対象を先に固定するのか、条件を満たす対象を自分で選ぶのかを確認します。量化の順序が変わると、どの変数を選び方に使えるかも変わります。

記述式の翻訳は ∀ x : ℝ, ∃ y : ℝ, x < y です。証明は補充演習です。
"

/-- 実数には最大元がない。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  Hint (strict := true) "任意の実数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "それより大きい実数を具体的に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`use {x} + 1`"
  use x + 1
  Hint (strict := true) "選んだ値が条件を満たすことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.reviewInterDiff

Conclusion "
### 紙の証明
実数 x を任意に取る。y = x+1 と置くと、1 が正であることから y は x より大きい。この選び方はどの実数にも使えるので実数に最大元はない。
"
