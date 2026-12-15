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
  change a ∈ ({a} : Set α)
  Hint "一元集合への所属は元の等号と同値です。"
  exact Set.mem_singleton_iff.mpr rfl

NewDefinition TextII.cantorSingleton

Conclusion "自分自身は一元集合に属するを確認しました。"
