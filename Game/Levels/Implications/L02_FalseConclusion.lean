import Game.Topics.Implications

World "Implications"
Level 2
Title "含意の結論そのものは偽"

Introduction "
前問で証明した含意の結論は「3は偶数」です。本問ではその否定を証明します。整数の偶数条件を余りの条件に直す定理 `Int.even_iff` を使います。
"

/-- 含意の結論そのものは偽。 -/
Statement : ¬ Even (3 : ℤ) := by
  Hint (strict := true) "整数が偶数であることを、2 で割った余りが 0 であることに直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Int.even_iff]`"
  rw [Int.even_iff]
  Hint (strict := true) "3 を 2 で割った余りは 1 です。0 と異なることを確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem Int.even_iff

Conclusion "
### 紙の証明
3 を 2 で割った余りは 1 だから、3 は偶数ではない。前問の含意が真だったことと矛盾しない。含意だけから結論を取り出すには、前提が真であるという証明も必要になる。
"
