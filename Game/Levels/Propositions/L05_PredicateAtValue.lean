import Game.Topics.Propositions

World "Propositions"
Level 5
Title "命題関数に値を代入する"

Introduction "
### 命題関数
`SquareNonnegative : ℝ → Prop` は実数を受け取り、命題を返す関数です。定義は `def SquareNonnegative (x : ℝ) : Prop := 0 ≤ x ^ 2` です。
関数そのものと、その値 `SquareNonnegative (-3) : Prop` を区別します。今回は -3 を指定した命題を証明します。`unfold` で定義を開くと、通常の不等式になります。
"

/-- 命題関数に値を代入する。 -/
Statement : SquareNonnegative (-3) := by
  Hint (strict := true) "負の入力でも、その二乗の符号を調べる問題です。述語を不等式に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold SquareNonnegative`"
  unfold SquareNonnegative
  Hint (strict := true) "負の数を二度掛けると正です。左辺の 0 と二乗の値 9 を比べます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTactic unfold
NewDefinition SquareNonnegative

Conclusion "
### 紙の証明
-3を代入すると 0 ≤ (-3)² = 9 です。したがって命題は真です。
関数は `ℝ → Prop`、値を入れた結果は `Prop` です。`unfold` はその命題が何を要求しているかを明らかにする操作です。
"
