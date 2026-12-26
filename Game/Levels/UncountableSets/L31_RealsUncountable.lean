import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 31
Title "実数は非可算"

Introduction "
二値列から実数への単射が手に入りました。第8問の非可算性をどこまで移せるでしょうか。

第9問の定理に必要なのは単射です。すべての実数をこの方法で表せることは要求されません。
"

/-- 実数は非可算。 -/
Statement : ¬ Countable ℝ := by
  Hint "定義域を二値列全体、終域を実数全体として、第9問の定理に第30問と第8問の結果を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable`"
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable

NewTheorem TextII.bitSeqNotCountable TextII.notCountableOfInj TextII.ternaryInj

Conclusion "
### 紙の証明
二値列全体は非可算で、三進級数により実数全体へ単射で移せます。もし実数に重複のない番号が振れたら、同じ番号で二値列を区別できてしまいます。したがって実数は非可算です。
"
