import Game.Topics.SetFamilies

World "SetFamilies"
Level 14
Title "Archimedes性：実数より大きい自然数"

Introduction "
実数 x より大きな自然数が存在します。今回はArchimedes性を既知として使い、証明は実数論に譲ります。(n : ℝ) は自然数を実数へ型変換したものです。
"

/-- Archimedes性：実数より大きい自然数。 -/
Statement (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  Hint (strict := true) "自然数は実数の中で上に有界ではありません。与えられた実数を超える自然数の存在定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact exists_nat_gt {x}`"
  exact exists_nat_gt x

NewTheorem exists_nat_gt

Conclusion "
### 証明を振り返る
どの実数 x を上界の候補に選んでも、それより大きい自然数があります。実数の中で自然数全体には上界がないというのが、ここで使ったアルキメデス性です。
"
