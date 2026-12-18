import Game.Topics.Quantifiers

World "Quantifiers"
Level 1
Title "任意の実数の平方は非負"

Introduction "
第1回第10問では、束縛変数の名前を変えても命題の意味が変わらないことを確かめました。今回は、そこで使った平方の非負性そのものを証明します。`intro x` で受け取る実数について、何を仮定してよいでしょうか。
"

/-- 任意の実数の平方は非負。 -/
Statement : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  Hint "どの実数についても成り立つ主張です。符号を決めずに実数を一つ固定します。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "その実数が負でも、二乗は 0 以上です。二乗の非負性を使いましょう。"
  Hint (hidden := true) "入力例　`exact sq_nonneg {x}`"
  exact sq_nonneg x

Conclusion "
### 証明を振り返る
`intro x` で固定した `x` の符号は分かりません。`sq_nonneg x` はどの実数にも使えるので、これで全称命題が示せます。第21問では、この命題を否定するとどんな文になるかを調べます。
"
