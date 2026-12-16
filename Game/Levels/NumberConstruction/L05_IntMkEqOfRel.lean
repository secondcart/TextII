import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 5
Title "同値関係から商型の等号"

Introduction "
intSetoid は反射性・対称性・推移性をまとめ、MyInt はその Quotient です。mkInt は代表元から同値類を作ります。
"

/-- 同値関係から商型の等号。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  Hint (strict := true) "同値な代表元は同じ同値類です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Quotient.sound {h}`"
  exact Quotient.sound h

NewDefinition TextII.MyInt TextII.intSetoid TextII.mkInt
NewTheorem TextII.intRelTrans

Conclusion "
### 証明を振り返る
二組が同じ形式的な差を表せば、商の中では同じ整数です。代表元の同値性が商型の等号を証明する根拠になります。
"
