import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 26
Title "正則性公理：共通の元を持たない元"

Introduction "
正則性は非空の A のすべての元についてではなく、A と共通の元を持たない元が少なくとも一つ存在するという条件です。
"

/-- 正則性公理：共通の元を持たない元。 -/
Statement {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  Hint (strict := true) "非空性の証明を正則性の仮定に渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hFound} {A} {hA}`"
  exact hFound A hA

NewDefinition TextII.FoundationAxiom
NewTheorem TextII.emptyExistsUnique

Conclusion "
### 証明を振り返る
正則性公理により、空でない A の中に A と元を共有しない x が取れます。x に属する対象を一つ取っても、それは A の外にあります。
"
