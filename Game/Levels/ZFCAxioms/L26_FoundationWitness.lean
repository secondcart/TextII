import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 26
Title "正則性公理が保証する元"

Introduction "
空でない集合 `A` の元を一つ選びます。その元の中に、`A` の元が一つも入っていないように選べるでしょうか。正則性公理はそのような元の存在を保証します。
"

/-- 正則性公理が保証する元。 -/
Statement {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  Hint "`{hFound}` が集合の次に要求する、非空であることの証明を探しましょう。"
  Hint (hidden := true) "入力例　`exact {hFound} {A} {hA}`"
  exact hFound A hA

NewDefinition TextII.FoundationAxiom

NewTheorem TextII.foundationWitness
DisabledTheorem TextII.foundationWitness

Conclusion "
### 証明を振り返る
`hA` は `A` に元があるという証明です。正則性によって得た `x ∈ A` に対し、`y ∈ x` なら `y ∉ A` です。ここで空なのは `x` と `A` の共通部分です。
"
