import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 9
Title "抽象的な部分集合の反射性"

Introduction "抽象的な部分集合の反射性。どの仮定が必要かを確認しながら証明しましょう。"

/-- 抽象的な部分集合の反射性。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  Hint "A の任意の元を取ります。"
  intro x hx
  Hint "同じ A への所属が結論です。"
  exact hx

NewTheorem TextII.binaryUnionExists

Conclusion "抽象的な部分集合の反射性を証明できました。"
