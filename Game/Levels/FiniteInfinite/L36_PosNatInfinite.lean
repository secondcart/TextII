import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 36
Title "正の自然数全体は無限である"

Introduction "
正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

正の偶数の真部分集合性と、二倍する写像の単射性を利用します。
"

/-- 正の自然数全体は無限である。 -/
Statement : Infinite TextII.PosNat := by
  Hint (strict := true) "既に得られた真部分集合性と単射性から無限性を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Infinite.of_injective_to_set TextII.evensProper TextII.doubleToEvensBijective.1`"
  exact Infinite.of_injective_to_set TextII.evensProper TextII.doubleToEvensBijective.1

NewTheorem TextII.dedekindInfinite

Conclusion "
### 証明を振り返る
正の自然数全体は、2 倍写像によって真部分集合である正の偶数全体と全単射を持ちます。これが無限であることの証拠です。
"
