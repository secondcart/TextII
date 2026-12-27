import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 4
Title "2 の元は 0 と 1"

Introduction "
1 は 0 だけを含みます。1 の後者を 2 とすると、そこには何が加わりますか。
"

/-- 2 の元は 0 と 1。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  Hint "`TextII.twoOf` を `TextII.oneOf` の後者として書き直します。"
  Hint (hidden := true) "入力例　`change {E} {x} ({s} (TextII.oneOf {z} {s})) ↔ _`"
  change E x (s (TextII.oneOf z s)) ↔ _
  Hint "後者への所属を、1 に入る場合と 1 自身の場合に分ける式を使います。"
  Hint (hidden := true) "入力例　`rw [{hs} (TextII.oneOf {z} {s}) {x}]`"
  rw [hs (TextII.oneOf z s) x]
  Hint "第3問で得た同値を使い、1 への所属を等式に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.memOne {E} {z} {s} {hz} {hs} {x}]`"
  rw [TextII.memOne E z s hz hs x]

NewDefinition TextII.twoOf
NewTheorem TextII.memTwo
DisabledTheorem TextII.memTwo

Conclusion "
### 証明を振り返る
2 の元は、1 に入っていた 0 と、1 自身です。`2 = {0, 1}` と書けます。
"
