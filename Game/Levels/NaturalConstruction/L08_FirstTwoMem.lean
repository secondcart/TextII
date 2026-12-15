import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 8
Title "帰納的集合は1と2を含む"

Introduction "ここからは対象同士の所属 E と通常の Lean の部分集合への所属を区別します。I は Set U です。"

/-- 帰納的集合は1と2を含む。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  Hint "帰納的集合は0を含みます。"
  have h0 : z ∈ I := hI.1
  Hint "後者についての閉性を使います。"
  have h1 : s z ∈ I := hI.2 z h0
  Hint "閉性をもう一度使います。"
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  Hint "二つの結果をまとめます。"
  exact ⟨h1, h2⟩

NewDefinition TextII.IsInductiveSet
NewTheorem TextII.oneSubsetTwo

Conclusion "帰納的集合は1と2を含むを証明できました。"
