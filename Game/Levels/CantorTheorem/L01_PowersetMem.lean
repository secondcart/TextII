import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 1
Title "冪集合への所属条件"

Introduction "Set α は型 α の部分集合全体、Set.powerset A は指定された集合 A の部分集合全体です。今回は両者を区別して使います。"

/-- 冪集合への所属条件。 -/
Statement {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  Hint "冪集合に属することは部分集合であることと定義上同じです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl


Conclusion "冪集合への所属条件を確認しました。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 冪集合に属することは部分集合であることと定義上同じです。 Lean：`rfl`"
