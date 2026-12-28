import Game.Topics.Implications

World "Implications"
Level 2
Title "含意の結論そのものは偽"

Introduction "
第1問の含意の結論は「3 は偶数」です。ここでは、その否定を証明します。整数の偶数性を余りの条件に直す定理 `Int.even_iff` を使います。
"

/-- 含意の結論そのものは偽。 -/
Statement : ¬ Even (3 : ℤ) := by
  Hint "整数が偶数であることを、2 で割った余りが 0 であることに直します。"
  Hint (hidden := true) "入力例　`rw [Int.even_iff]`"
  rw [Int.even_iff]
  Hint "3 を 2 で割った余りは 1 です。0 と異なることを確かめます。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewTheorem Int.even_iff

Conclusion "
### 紙の証明
3 を 2 で割った余りは 1 なので、3 は偶数ではありません。第1問の含意が真であることと両立します。`P → Q` から `Q` を取り出すには、前提 `P` の証明も必要です。

### 紙で考える課題
`P` を「2 は奇数」、`Q` を「3 は偶数」とします。`P`、`Q`、`P → Q` の真偽をそれぞれ答え、含意が真でも結論が偽であり得る理由を説明しましょう。
"
