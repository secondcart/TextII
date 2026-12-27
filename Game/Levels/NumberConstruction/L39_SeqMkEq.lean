import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 39
Title "Cauchy 列の同値性から商型の等号へ"

Introduction "
第35・36・38問から、列を同値類にまとめられます。整数や有理数を作ったときと同じく、類の等号には何を示せば十分でしょうか。

有理 Cauchy 列の商型を `TextII.MyReal`、列をその類に送る写像を `TextII.mkReal` と書きます。
"

/-- Cauchy 列の同値性から商型の等号へ。 -/
Statement (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  Hint "`Quotient.sound` に、二列の同じ番号での差が 0 に近づくという証明を渡します。"
  Hint (hidden := true) "入力例　`exact Quotient.sound {h}`"
  exact Quotient.sound h

NewDefinition TextII.MyReal TextII.seqSetoid TextII.mkReal
NewTheorem TextII.seqRelTrans

Conclusion "
### 証明を振り返る
`TextII.seqRel q r` が成り立てば、`TextII.mkReal q = TextII.mkReal r` です。二つの数列のすべての項が一致する必要はありません。
"
