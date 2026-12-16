import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 39
Title "Cauchy列の同値性から商型の等号"

Introduction "
seqSetoid は列の同値関係をまとめた Setoid です。MyReal はその商型で、実数の順序や完備性をまだ実装していません。
"

/-- Cauchy列の同値性から商型の等号。 -/
Statement (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  Hint (strict := true) "代表元の同値性から商型の等号へ移ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact Quotient.sound {h}`"
  exact Quotient.sound h

NewDefinition TextII.MyReal TextII.seqSetoid TextII.mkReal
NewTheorem TextII.seqRelTrans

Conclusion "
### 証明を振り返る
項ごとの差が 0 に近づく二列は、商を作る同値関係で結ばれます。各項が等しくなくても、その同値類は同じ実数です。
"
