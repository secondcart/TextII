import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 7
Title "演習25.1(2)-B：1 は2の部分集合"

Introduction "演習25.1(2)-B：1 は2の部分集合。仮定と証明目標を確認しましょう。"

/-- 演習25.1(2)-B：1 は2の部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  Hint "1 の任意の元を取ります。"
  intro x hx
  Hint "1 の元は1の後者にも属します。"
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx

NewTheorem TextII.oneMemTwo

Conclusion "所属は1自身が2の元であること、包含は1の各元が2の元であることです。両者を区別しましょう。"
