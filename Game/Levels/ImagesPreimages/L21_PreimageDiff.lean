import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 21
Title "補足：差集合の逆像"

Introduction "差集合についても逆像は等号を保ちます。"

/-- 補足：差集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "差集合の所属は連言と否定です。"
  Hint (hidden := true) "入力例：`change (f x ∈ C ∧ f x ∉ D) ↔ (f x ∈ C ∧ f x ∉ D)`。変数名は画面に合わせてください。"
  change (f x ∈ C ∧ f x ∉ D) ↔ (f x ∈ C ∧ f x ∉ D)
  Hint "両辺は同じ命題です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl


Conclusion "逆像と集合演算の対応を確認しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の入力 x を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 差集合の所属は連言と否定です。 Lean：`change (f x ∈ C ∧ f x ∉ D) ↔ (f x ∈ C ∧ f x ∉ D)`\n4. 両辺が定義上等しいことを確認する。 両辺は同じ命題です。 Lean：`rfl`"
