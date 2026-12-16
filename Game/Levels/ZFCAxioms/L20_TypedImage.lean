import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 20
Title "通常のLeanでの像の存在"

Introduction "
終域の型 β が既にあるため、通常の Lean の像は直接作れます。これは ZFC の置換公理図式そのものを証明したものではありません。
"

/-- 通常のLeanでの像の存在。 -/
Statement {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  Hint (strict := true) "像を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{f} '' {A}, ?_⟩`"
  refine ⟨f '' A, ?_⟩
  Hint (strict := true) "任意の終域の元について所属を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "像の所属条件は定義上同じです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.identityReplacement

Conclusion "
### 証明を振り返る
型付き集合で像を作るには、もとの集合にその値の原像があることを所属条件にします。これが写像の出力全体を集める操作です。
"
