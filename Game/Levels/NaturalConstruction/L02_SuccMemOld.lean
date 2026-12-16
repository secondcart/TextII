import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 2
Title "元の集合の元は後者にも属する"

Introduction "
空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

後者の所属条件に帰着します。
"

/-- 元の集合の元は後者にも属する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  Hint (strict := true) "後者の所属条件に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply ({hs} {x} {y}).mpr`"
  apply (hs x y).mpr
  Hint (strict := true) "元の集合に属する場合を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "目標は `{E} {y} {x}` です。仮定を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hy}`"
  exact hy

NewTheorem TextII.selfMemSucc

Conclusion "
### 証明を振り返る
後者を作る際にもとの元は失われません。各元が後者にも入ることから、元の集合は後者の部分集合になると分かります。
"
