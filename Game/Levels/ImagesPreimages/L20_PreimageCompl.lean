import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 20
Title "命題15.2：補集合の逆像"

Introduction "左辺の補集合は終域、右辺の補集合は定義域を全体集合とします。"

/-- 命題15.2：補集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "逆像と補集合の所属を展開すると両辺は同じ否定になります。"
  Hint (hidden := true) "入力例：`change (¬ f x ∈ C) ↔ (¬ f x ∈ C)`。変数名は画面に合わせてください。"
  change (¬ f x ∈ C) ↔ (¬ f x ∈ C)
  Hint "同じ命題の同値です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl


Conclusion "型によって全体集合が区別されます。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の入力 x を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 逆像と補集合の所属を展開すると両辺は同じ否定になります。 Lean：`change (¬ f x ∈ C) ↔ (¬ f x ∈ C)`\n4. 両辺が定義上等しいことを確認する。 同じ命題の同値です。 Lean：`rfl`"
