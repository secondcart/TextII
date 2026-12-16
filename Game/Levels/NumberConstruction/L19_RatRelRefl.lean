import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 19
Title "有理数の関係：反射性"

Introduction "
分母は 0 でないという証明を持たせます。`rw [TextII.ratRel_iff]` で分数の同値性を交差積の等式に直し、非零条件をどこで使うかに注目しましょう。

ここで示すのは `TextII.ratRel p p` です。
"

/-- 有理数の関係：反射性。 -/
Statement (p : TextII.RatPair) : TextII.ratRel p p := by
  Hint (strict := true) "交差積の等式に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff]`"
  rw [TextII.ratRel_iff]
  Hint (strict := true) "乗法の交換法則です。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewDefinition TextII.ratRel
NewTheorem TextII.fracDen TextII.ratRel_iff

Conclusion "
### 証明を振り返る
同じ分数を二度使うと交差積の条件は、分子と分母を掛ける順序を交換した等式です。整数の乗法の交換法則から反射性が得られます。
"
