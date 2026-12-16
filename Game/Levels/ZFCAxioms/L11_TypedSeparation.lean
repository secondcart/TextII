import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 11
Title "型付き集合における分出"

Introduction "通常の Set α は述語であるため、部分集合を直接作れます。抽象的な所属関係では分出に相当する存在仮定が必要です。"

/-- 型付き集合における分出。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  Hint "前回定義した限定集合を証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.restrictSet A P, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.restrictSet A P, ?_⟩
  Hint "任意の元について所属条件を確認します。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "所属条件は定義上同じです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.selfInPower

Conclusion "型付き集合における分出を証明できました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 前回定義した限定集合を証人にします。 Lean：`refine ⟨TextII.restrictSet A P, ?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 任意の元について所属条件を確認します。 Lean：`intro x`\n3. 両辺が定義上等しいことを確認する。 所属条件は定義上同じです。 Lean：`rfl`"
