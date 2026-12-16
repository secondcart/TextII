import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 9
Title "抽象的な部分集合の反射性"

Introduction "
A と B をまず一つの対にまとめてから、その元の中身を集めます。和集合と冪集合では、元を一段下りるのか、部分集合を一つの元と見るのかが違います。

ここで示すのは `TextII.ObjectSubset E A A` です。
"

/-- 抽象的な部分集合の反射性。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  Hint (strict := true) "{A} の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "同じ {A} への所属が結論です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

NewTheorem TextII.binaryUnionExists

Conclusion "
### 証明を振り返る
部分集合の定義で両側に同じ集合を置くと、任意の元について同じ所属命題からそれ自身を導くことになります。
"
