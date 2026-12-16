import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 5
Title "同値関係から商型の等号"

Introduction "intSetoid は反射性・対称性・推移性をまとめ、MyInt はその Quotient です。mkInt は代表元から同値類を作ります。"

/-- 同値関係から商型の等号。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  Hint "同値な代表元は同じ同値類です。"
  Hint (hidden := true) "入力例：`exact Quotient.sound h`。変数名は画面に合わせてください。"
  exact Quotient.sound h

NewDefinition TextII.MyInt TextII.intSetoid TextII.mkInt
NewTheorem TextII.intRelTrans

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 同値な代表元は同じ同値類です。 Lean：`exact Quotient.sound h`"
