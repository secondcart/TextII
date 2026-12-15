import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 7
Title "対角集合は写像の像に含まれない"

Introduction "対角集合は写像の像に含まれない。定義と仮定の意味を確認しながら証明しましょう。"

/-- 対角集合は写像の像に含まれない。 -/
Statement {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  Hint "像への所属を仮定します。"
  intro h
  Hint "像の定義により原像 a とその等式 ha を取り出します。"
  rcases h with ⟨a, ha⟩
  Hint "直前の不一致の定理に、等式の向きを反転して適用します。"
  exact TextII.cantorDiagonalNe f a ha.symm

NewTheorem TextII.cantorDiagonalNe TextII.cantorMissingRange

Conclusion "対角集合は写像の像に含まれないを確認しました。"
