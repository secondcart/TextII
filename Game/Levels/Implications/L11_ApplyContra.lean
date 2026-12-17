import Game.Topics.Implications

World "Implications"
Level 11
Title "対偶の定理を具体的な整数に使う"

Introduction "
第7問の「4 の倍数ならば偶数」を使って、「偶数でなければ 4 の倍数ではない」を証明しましょう。第5問で示した `TextII.contraIff` のどちら向きが使えるでしょうか。
"

/-- 対偶の定理を具体的な整数に使う。 -/
Statement (n : ℤ) : ¬ Even n → ¬ (4 ∣ n) := by
  Hint "これは「4 の倍数ならば偶数」の対偶です。元の含意から対偶を導く向きを使い、ゴールを元の含意に戻しましょう。"
  Hint (hidden := true) "入力例　`apply (TextII.contraIff (4 ∣ {n}) (Even {n})).mp`"
  apply (TextII.contraIff (4 ∣ n) (Even n)).mp
  Hint "4 の倍数なら偶数であることを、すでに任意の整数について証明しました。"
  Hint (hidden := true) "入力例　`exact TextII.evenOfFour {n}`"
  exact TextII.evenOfFour n

NewTheorem TextII.contraIff TextII.evenOfFour

Conclusion "
### 紙の証明
`n` が偶数でないとします。もし `n` が 4 の倍数なら、第7問より `n` は偶数になり、仮定に反します。したがって `n` は 4 の倍数ではありません。

`TextII.contraIff` の順方向 `.mp` は、元の含意から対偶を導きます。`apply` で使うと、対偶を証明するために必要な元の含意がゴールに残ります。
"
