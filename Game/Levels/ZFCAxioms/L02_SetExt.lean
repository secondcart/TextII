import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 2
Title "通常のLeanの集合の外延性"

Introduction "通常の Set α の外延性は Lean 内で証明済みの定理です。抽象的な関係 E の外延性を仮定することとは区別します。"

/-- 通常のLeanの集合の外延性。 -/
Statement {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "必要な同値は仮定にあります。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewTheorem TextII.equalOfSameMembers

Conclusion "通常のLeanの集合の外延性を証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 得られた証明を現在の結論に適用する。 必要な同値は仮定にあります。 Lean：`exact h`"
