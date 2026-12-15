import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 11
Title "型付き集合における分出"

Introduction "通常の Set α は述語であるため、部分集合を直接作れます。抽象的な所属関係では分出に相当する存在仮定が必要です。"

/-- 型付き集合における分出。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  Hint "前回定義した限定集合を証人にします。"
  refine ⟨TextII.restrictSet A P, ?_⟩
  Hint "任意の元について所属条件を確認します。"
  intro x
  Hint "所属条件は定義上同じです。"
  rfl

NewTheorem TextII.selfInPower

Conclusion "型付き集合における分出を証明できました。"
