import Game.Topics.Propositions

World "Propositions"
Level 8
Title "全称量化で変数を束縛する"

Introduction "
`∀ x : ℝ, SquareNonnegative x` はすべての実数 x について平方が非負だという命題です。x は `∀` の作用範囲内で束縛されています。
前のレベルでは変数が最初から仮定欄にありました。今回はゴールに `∀` があるので、まず任意の実数を受け取ります。
"

/-- 全称量化で変数を束縛する。 -/
Statement : ∀ x : ℝ, SquareNonnegative x := by
  Hint (strict := true) "すべての実数に共通する性質を示すので、値を指定せず実数を一つ固定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "選んだ実数についての述語を、0 と二乗を比べる不等式に直します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold SquareNonnegative`"
  unfold SquareNonnegative
  Hint (strict := true) "固定した実数の符号にかかわらず、二乗の非負性が使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact sq_nonneg {x}`"
  exact sq_nonneg x

Conclusion "
### 証明を振り返る
任意の実数 x を取ると、平方の非負性から 0 ≤ x² です。x の選び方に特別な条件がないため、全称命題が成立します。
`intro x` は、具体的な値を勝手に選ぶ操作ではありません。
"
