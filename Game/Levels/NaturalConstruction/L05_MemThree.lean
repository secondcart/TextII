import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 5
Title "3 の元は 0、1、2"

Introduction "
第4問の 2 をもう一度後者に進めると、3 の所属条件の括弧はどこに付きますか。
"

/-- 3 の元は 0、1、2。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  Hint "`TextII.threeOf` の最後の一回だけを見て、2 の後者に直します。"
  Hint (hidden := true) "入力例　`change {E} {x} ({s} (TextII.twoOf {z} {s})) ↔ _`"
  change E x (s (TextII.twoOf z s)) ↔ _
  Hint "`{hs}` で新しく加わる 2 を切り分けます。"
  Hint (hidden := true) "入力例　`rw [{hs} (TextII.twoOf {z} {s}) {x}]`"
  rw [hs (TextII.twoOf z s) x]
  Hint "選言の左側に残る 2 への所属に、第4問の定理を使います。"
  Hint (hidden := true) "入力例　`rw [TextII.memTwo {E} {z} {s} {hz} {hs} {x}]`"
  rw [TextII.memTwo E z s hz hs x]

NewDefinition TextII.threeOf
NewTheorem TextII.memThree
DisabledTheorem TextII.memThree

Conclusion "
### 紙の証明
3 は 2 の後者です。したがって `x` が 3 に入るのは、2 に入るか、2 自身に等しいときです。第4問により前者は「0 または 1 に等しい」と言い換えられます。合わせて `3 = {0, 1, 2}` です。
"
