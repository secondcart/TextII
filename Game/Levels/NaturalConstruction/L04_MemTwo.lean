import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 4
Title "2 の元は0と1"

Introduction "
空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

式を整理して `E x (s (TextII.oneOf z s)) ↔ x = z ∨ x = TextII.oneOf z s` という形で考えてみましょう。
"

/-- 2 の元は0と1。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  Hint (strict := true) "2 は1の後者です。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {E} {x} ({s} (TextII.oneOf {z} {s})) ↔ _`"
  change E x (s (TextII.oneOf z s)) ↔ _
  Hint (strict := true) "後者の所属条件に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hs} (TextII.oneOf {z} {s}) {x}]`"
  rw [hs (TextII.oneOf z s) x]
  Hint (strict := true) "1 の所属条件を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.memOne {E} {z} {s} {hz} {hs} {x}]`"
  rw [TextII.memOne E z s hz hs x]

NewDefinition TextII.twoOf
NewTheorem TextII.memOne

Conclusion "
### 証明を振り返る
1 がすでに持つ元 0 に、1 自身を加えたものが 2 です。したがって 2 に属することは 0 または 1 に等しいことです。
"
