import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 31
Title "実数は非可算"

Introduction "
二値列全体が非可算だと分かっています。実数や閉区間への単射を用意した今、もし終域が可算ならどうなるかを考えます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 実数は非可算。 -/
Statement : ¬ Countable ℝ := by
  Hint (strict := true) "非可算な0–1無限列全体から実数への単射を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable`"
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable

NewTheorem TextII.bitSeqNotCountable TextII.notCountableOfInj TextII.ternaryInj

Conclusion "
### 紙の証明
二値列全体から実数への三進符号は単射である。もし実数が可算なら、その単射の後に実数の番号付けを合成して二値列全体も可算になる。これは対角線論法で示した非可算性に反する。
"
