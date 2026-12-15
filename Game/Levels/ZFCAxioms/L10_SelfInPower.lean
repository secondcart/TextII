import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 10
Title "冪集合公理：集合自身は冪集合の元"

Introduction "冪集合公理：集合自身は冪集合の元。どの仮定が必要かを確認しながら証明しましょう。"

/-- 冪集合公理：集合自身は冪集合の元。 -/
Statement {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  Hint "冪集合公理から P と所属条件を得ます。"
  rcases hPower A with ⟨P, hP⟩
  Hint "P とその所属条件を保持し、残る所属を証明します。"
  refine ⟨P, hP, ?_⟩
  Hint "A への冪集合の所属を部分集合の条件に帰着します。"
  apply (hP A).mpr
  Hint "集合自身は自身の部分集合です。"
  exact TextII.objectSubsetRefl E A

NewDefinition TextII.PowerAxiom
NewTheorem TextII.objectSubsetRefl

Conclusion "冪集合公理：集合自身は冪集合の元を証明できました。"
