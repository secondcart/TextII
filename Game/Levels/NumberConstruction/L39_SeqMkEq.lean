import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 39
Title "Cauchy列の同値性から商型の等号"

Introduction "seqSetoid は列の同値関係をまとめた Setoid です。MyReal はその商型で、実数の順序や完備性をまだ実装していません。"

/-- Cauchy列の同値性から商型の等号。 -/
Statement (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  Hint "代表元の同値性から商型の等号へ移ります。"
  Hint (hidden := true) "入力例：`exact Quotient.sound h`。変数名は画面に合わせてください。"
  exact Quotient.sound h

NewDefinition TextII.MyReal TextII.seqSetoid TextII.mkReal
NewTheorem TextII.seqRelTrans

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 代表元の同値性から商型の等号へ移ります。 Lean：`exact Quotient.sound h`"
