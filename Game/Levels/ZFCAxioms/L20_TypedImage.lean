import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 20
Title "通常のLeanでの像の存在"

Introduction "終域の型 β が既にあるため、通常の Lean の像は直接作れます。これは ZFC の置換公理図式そのものを証明したものではありません。"

/-- 通常のLeanでの像の存在。 -/
Statement {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  Hint "像を証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨f '' A, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨f '' A, ?_⟩
  Hint "任意の終域の元について所属を比較します。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "像の所属条件は定義上同じです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.identityReplacement

Conclusion "通常のLeanでの像の存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 像を証人にします。 Lean：`refine ⟨f '' A, ?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 任意の終域の元について所属を比較します。 Lean：`intro y`\n3. 両辺が定義上等しいことを確認する。 像の所属条件は定義上同じです。 Lean：`rfl`"
