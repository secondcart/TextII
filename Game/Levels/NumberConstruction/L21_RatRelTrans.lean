import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 21
Title "有理数の関係：非零分母による消去"

Introduction "
分母は 0 でないという証明を持たせます。`rw [TextII.ratRel_iff]` で分数の同値性を交差積の等式に直し、非零条件をどこで使うかに注目しましょう。

ここで示すのは `TextII.ratRel p r` です。
"

/-- 有理数の関係：非零分母による消去。 -/
Statement (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  Hint (strict := true) "第一の交差積です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff] at {hp}`"
  rw [TextII.ratRel_iff] at hp
  Hint (strict := true) "第二の交差積です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff] at {hq}`"
  rw [TextII.ratRel_iff] at hq
  Hint (strict := true) "示すべき等式を明示します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.ratRel_iff]`"
  rw [TextII.ratRel_iff]
  Hint (strict := true) "中間の分母は非零です。右から掛けた等式に帰着させます。"
  Hint (hidden := true) (strict := true) "入力例　`apply mul_right_cancel₀ {q}.2.property`"
  apply mul_right_cancel₀ q.2.property
  Hint (strict := true) "第一の等式に {r} の分母、第二の等式に {p} の分母を掛けて加えます。"
  Hint (hidden := true) (strict := true) "入力例　`linear_combination {r}.2.val * {hp} + {p}.2.val * {hq}`"
  linear_combination r.2.val * hp + p.2.val * hq

NewTheorem TextII.ratRelSymm mul_right_cancel₀

Conclusion "
### 証明を振り返る
二つの交差積の等式に両端の分母を掛けてつなぐと、中間の分母が共通因子になります。これを消せるのは、その分母が 0 でないからです。
"
