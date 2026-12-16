import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 2
Title "通常のLeanの集合の外延性"

Introduction "
通常の Set α の外延性は Lean 内で証明済みの定理です。抽象的な関係 E の外延性を仮定することとは区別します。
"

/-- 通常のLeanの集合の外延性。 -/
Statement {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "必要な同値は仮定にあります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.equalOfSameMembers

Conclusion "
### 証明を振り返る
Lean の集合でも、各 x で二つの所属条件が同値なら外延性によって集合が一致します。抽象的な所属関係で仮定した原理の具体例です。
"
