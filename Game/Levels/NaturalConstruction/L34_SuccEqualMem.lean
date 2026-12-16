import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 34
Title "後者が等しく元が異なるなら所属が成立する"

Introduction "
後者が同じなら、x は自分の後者だけでなく y の後者にも属します。そこから x = y の場合を除くと何が残るでしょうか。
"

/-- 後者が等しく元が異なるなら所属が成立する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  Hint (strict := true) "{x} は自身の後者に属します。途中で使う `{E} {x} ({s} {x})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : {E} {x} ({s} {x}) := TextII.selfMemSucc {E} {s} {hs} {x}`"
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  Hint (strict := true) "後者の等号を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint (strict := true) "後者の所属条件を二つの場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hs} {y} {x}).mp {hx} with hm | heq`"
  rcases (hs y x).mp hx with hm | heq
  Hint (strict := true) "元の集合への所属なら結論です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hm}`"
  exact hm
  Hint (strict := true) "{x} と {y} が等しい場合は仮定に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim ({hne} {heq})`"
  exact False.elim (hne heq)

NewTheorem TextII.succNotZero

Conclusion "
### 紙の証明
x は s(x) の元であり、仮定より s(y) の元でもある。後者の定義から x は y の元であるか y 自身に等しい。後者の可能性は仮定で除かれるから、x は y の元である。
"
