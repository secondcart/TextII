import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 4
Title "2 の元は0と1"

Introduction "2 の元は0と1。仮定と証明目標を確認しましょう。"

/-- 2 の元は0と1。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  Hint "2 は1の後者です。"
  change E x (s (TextII.oneOf z s)) ↔ x = z ∨ x = TextII.oneOf z s
  Hint "後者の所属条件に直します。"
  rw [hs (TextII.oneOf z s) x]
  Hint "1 の所属条件を利用します。"
  rw [TextII.memOne E z s hz hs x]

NewDefinition TextII.twoOf
NewTheorem TextII.memOne

Conclusion "2 の元は0と1を証明できました。"
