import Game.Topics.Implications

World "Implications"
Level 2
Title "含意の結論そのものは偽"

Introduction "
前問で証明した含意の結論は「3は偶数」です。本問ではその否定を証明します。整数の偶数条件を余りの条件に直す定理 `Int.even_iff` を使います。
"

/-- 含意の結論そのものは偽。表示された命題を証明してください。 -/
Statement : ¬ Even (3 : ℤ) := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Int.even_iff]` で偶数を 2 で割った余りが0という条件に変えます。"
  rw [Int.even_iff]
  Hint "3を2で割った余りは1です。 で否定を証明します。"
  Hint (hidden := true) "3を2で割った余りは1です。`norm_num` で否定を証明します。"
  norm_num

NewTheorem Int.even_iff

Conclusion "
含意が真であっても結論が真とは限りません。P → Q と P の両方があって初めて Q が導けます。
"
