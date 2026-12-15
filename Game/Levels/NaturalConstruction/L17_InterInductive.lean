import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 17
Title "帰納的集合の共通部分も帰納的"

Introduction "帰納的集合の共通部分も帰納的。仮定と証明目標を確認しましょう。"

/-- 帰納的集合の共通部分も帰納的。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  Hint "帰納性の二条件に分けます。"
  constructor
  Hint "0 は両方の集合に属します。"
  exact ⟨hI.1, hK.1⟩
  Hint "共通部分の元を取ります。"
  intro x hx
  Hint "共通部分への所属を連言に直します。"
  change x ∈ I ∧ x ∈ K at hx
  Hint "両方の集合で後者についての閉性を使います。"
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩

NewTheorem TextII.omegaSubsetI

Conclusion "帰納的集合の共通部分も帰納的を証明できました。"
