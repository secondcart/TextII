import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 13
Title "代表元の乗法は可換"

Introduction "
(a−b)(c−d) の正の項を第一成分に、負の項の大きさを第二成分に集めます。積を展開して交差和でまとめた補題 `TextII.intMul_balance` が使えます。

順序対の各成分を比較します。
"

/-- 代表元の乗法は可換。 -/
Statement (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  Hint (strict := true) "順序対の各成分を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Prod.ext`"
  apply Prod.ext
  Hint (strict := true) "第一成分を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intMulPair]`"
  simp only [TextII.intMulPair]
  Hint (strict := true) "交換法則で整理します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring
  Hint (strict := true) "第二成分も展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intMulPair]`"
  simp only [TextII.intMulPair]
  Hint (strict := true) "交換法則で整理します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem TextII.intMulLeft

Conclusion "
### 証明を振り返る
形式的な差の積では、同符号の積を第一成分に、異符号の積を第二成分に集めます。因子の順序を交換しても両成分の値は変わりません。
"
