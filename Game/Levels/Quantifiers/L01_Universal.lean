import Game.Topics.Quantifiers

World "Quantifiers"
Level 1
Title "任意の実数の平方は非負"

Introduction "
全称命題は特定の数を選ぶのではなく、任意の実数について証明します。

ここで示すのは `∀ (x : ℝ), 0 ≤ x ^ 2` です。
"

/-- 任意の実数の平方は非負。 -/
Statement : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  Hint (strict := true) "どの実数についても成り立つ主張です。符号を決めずに実数を一つ固定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "その実数が負でも、二乗は 0 以上です。二乗の非負性を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`exact sq_nonneg {x}`"
  exact sq_nonneg x

Conclusion "
### 証明を振り返る
実数 x が非負なら二乗も非負です。負なら −x が正で、x² = (−x)² です。どの実数もこのいずれかなので、平方の非負性はすべての実数について成立します。
"
