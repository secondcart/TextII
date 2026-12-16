import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 9
Title "自分自身は一元集合に属する"

Introduction "自分自身は一元集合に属する。定義と仮定の意味を確認しながら証明しましょう。"

/-- 自分自身は一元集合に属する。 -/
Statement {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  Hint "一元集合の定義を明示します。"
  Hint (hidden := true) "入力例：`change a ∈ (\\{a} : Set α)`。変数名は画面に合わせてください。"
  change a ∈ ({a} : Set α)
  Hint "一元集合への所属は元の等号と同値です。"
  Hint (hidden := true) "入力例：`exact Set.mem_singleton_iff.mpr rfl`。変数名は画面に合わせてください。"
  exact Set.mem_singleton_iff.mpr rfl

NewDefinition TextII.cantorSingleton

Conclusion "自分自身は一元集合に属するを確認しました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 一元集合の定義を明示します。 Lean：`change a ∈ ({a} : Set α)`\n2. 得られた証明を現在の結論に適用する。 一元集合への所属は元の等号と同値です。 Lean：`exact Set.mem_singleton_iff.mpr rfl`"
