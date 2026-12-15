import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 26
Title "正則性公理：共通の元を持たない元"

Introduction "正則性は非空の A のすべての元についてではなく、A と共通の元を持たない元が少なくとも一つ存在するという条件です。"

/-- 正則性公理：共通の元を持たない元。 -/
Statement {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  Hint "非空性の証明を正則性の仮定に渡します。"
  exact hFound A hA

NewDefinition TextII.FoundationAxiom
NewTheorem TextII.emptyExistsUnique

Conclusion "正則性公理：共通の元を持たない元を証明できました。"
