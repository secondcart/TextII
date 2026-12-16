import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 5
Title "3 の元は0、1、2"

Introduction "
空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。
"

/-- 3 の元は0、1、2。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  Hint (strict := true) "3 を2の後者に直します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {E} {x} ({s} (TextII.twoOf {z} {s})) ↔ _`"
  change E x (s (TextII.twoOf z s)) ↔ _
  Hint (strict := true) "後者の所属条件を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hs} (TextII.twoOf {z} {s}) {x}]`"
  rw [hs (TextII.twoOf z s) x]
  Hint (strict := true) "2 の所属条件を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.memTwo {E} {z} {s} {hz} {hs} {x}]`"
  rw [TextII.memTwo E z s hz hs x]

NewDefinition TextII.threeOf
NewTheorem TextII.memTwo

Conclusion "
### 紙の証明
3 は 2 に 2 自身を加えた後者である。したがって 3 の元であるための必要十分条件は、2 の元であるか 2 そのものに等しいことである。2 の元は 0 と 1 なので三つの候補を得る。
"
