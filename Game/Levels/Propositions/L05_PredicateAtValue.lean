import Game.Topics.Propositions

World "Propositions"
Level 5
Title "命題関数に値を代入する"

Introduction "
### 命題関数
`SquareNonnegative : ℝ → Prop` は実数を受け取り、命題を返す関数です。定義は `def SquareNonnegative (x : ℝ) : Prop := 0 ≤ x ^ 2` です。
関数そのものと、その値 `SquareNonnegative (-3) : Prop` を区別します。今回は -3 を指定した命題を証明します。`unfold` で定義を開くと、通常の不等式になります。
"

/-- 命題関数に値を代入する。表示された命題を証明してください。 -/
Statement : SquareNonnegative (-3) := by
  Hint "定義を展開する。"
  Hint (hidden := true) "`unfold SquareNonnegative` で名前を定義の内容に置き換えましょう。"
  unfold SquareNonnegative
  Hint "(-3) の2乗は9です。 で不等式を確かめましょう。"
  Hint (hidden := true) "(-3) の2乗は9です。`norm_num` で不等式を確かめましょう。"
  norm_num

NewTactic unfold
NewDefinition SquareNonnegative

Conclusion "
-3を代入すると 0 ≤ (-3)² = 9 です。したがって命題は真です。
関数は `ℝ → Prop`、値を入れた結果は `Prop` です。`unfold` はその命題が何を要求しているかを明らかにする操作です。
"
