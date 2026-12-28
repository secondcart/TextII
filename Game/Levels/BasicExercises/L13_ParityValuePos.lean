import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 13
Title "ビットに割り当てる番号の正値性"

Introduction "
正の自然数 `n` に対し、`false` に `2n − 1`、`true` に `2n` を割り当てます。どちらの番号も正になるでしょうか。Lean の `ℕ` には `0` も含まれるので、ここでは `0 < n` を仮定します。
"

/-- ビットに割り当てる番号の正値性。 -/
Statement (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  Hint "ビットを二通りに分けて、引き算がある方から調べます。"
  Hint (hidden := true) "入力例　`cases {b}`"
  cases b
  Hint "`false` の規則で、正であることを示す式を書き出します。"
  Hint (hidden := true) "入力例　`change 0 < 2 * {n} - 1`"
  change 0 < 2 * n - 1
  Hint "自然数の引き算でも 0 で止まらない理由に、入力が正という仮定を使います。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "`true` の規則は二倍だけです。"
  Hint (hidden := true) "入力例　`change 0 < 2 * {n}`"
  change 0 < 2 * n
  Hint "正の数を二倍した結果の正値性を示します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition TextII.parityValue
NewTheorem TextII.reviewClassEqIff

Conclusion "
### 紙の証明
`n ≥ 1` なので `2n ≥ 2` です。したがって `2n − 1 ≥ 1` であり、`2n` も正です。`n = 0` を許すと、自然数の引き算では両方の番号が 0 になってしまいます。
"
