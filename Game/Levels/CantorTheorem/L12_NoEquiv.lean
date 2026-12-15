import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 12
Title "冪集合との全単射は存在しない"

Introduction "冪集合との全単射は存在しない。定義と仮定の意味を確認しながら証明しましょう。"

/-- 冪集合との全単射は存在しない。 -/
Statement (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  Hint "全単射が存在すると仮定します。"
  intro h
  Hint "Nonempty の証明から全単射 e を取り出します。"
  rcases h with ⟨e⟩
  Hint "全単射は全射なので、定理21.1の前半に矛盾します。"
  exact TextII.cantorNoSurj e e.surjective

NewTheorem TextII.cantorNoSurj

Conclusion "冪集合との全単射は存在しないを確認しました。"
