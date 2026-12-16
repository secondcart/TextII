import Game.Doc.Support
import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 34
Title "正の偶数全体は真部分集合"

Introduction "
正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

1が正の自然数でありながら正の偶数でないことを使います。
"

/-- 正の偶数全体は真部分集合。 -/
Statement : TextII.positiveEvens ≠ Set.univ := by
  Hint (strict := true) "等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "1が正の偶数でないという定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.oneNotPositiveEven`"
  apply TextII.oneNotPositiveEven
  Hint (strict := true) "等号の仮定で全体集合に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}]`"
  rw [h]
  Hint (strict := true) "目標は `TextII.posOne ∈ univ` です。全体集合への所属は真です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_univ TextII.posOne`"
  exact Set.mem_univ TextII.posOne

NewTheorem TextII.oneNotPositiveEven Set.mem_univ

Conclusion "
### 証明を振り返る
正の偶数はすべて正の自然数であり、1 は含みません。したがってこの包含は真の包含です。
"
