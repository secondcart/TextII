import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 5
Title "演習25.1(1)：3 の元は0、1、2"

Introduction "演習25.1(1)：3 の元は0、1、2。仮定と証明目標を確認しましょう。"

/-- 演習25.1(1)：3 の元は0、1、2。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  Hint "3 を2の後者に直します。"
  change E x (s (TextII.twoOf z s)) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s
  Hint "後者の所属条件を利用します。"
  rw [hs (TextII.twoOf z s) x]
  Hint "2 の所属条件を代入します。"
  rw [TextII.memTwo E z s hz hs x]

NewDefinition TextII.threeOf
NewTheorem TextII.memTwo

Conclusion "3 は0、1、2を元に持ちます。0は空集合、1は0だけを含む集合、2は0と1を含む集合なので、これらを代入すれば空集合と中括弧だけの表示になります。"
