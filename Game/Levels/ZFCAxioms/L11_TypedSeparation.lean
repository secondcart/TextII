import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 11
Title "型付き集合における分出"

Introduction "
通常の Set α は述語であるため、部分集合を直接作れます。抽象的な所属関係では分出に相当する存在仮定が必要です。
"

/-- 型付き集合における分出。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  Hint (strict := true) "前回定義した限定集合を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.restrictSet {A} {P}, ?_⟩`"
  refine ⟨TextII.restrictSet A P, ?_⟩
  Hint (strict := true) "任意の元について所属条件を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "所属条件は定義上同じです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.selfInPower

Conclusion "
### 証明を振り返る
Lean の型付き集合では、もとの集合への所属と述語を連言にした条件で、分出に対応する部分集合を指定できます。
"
