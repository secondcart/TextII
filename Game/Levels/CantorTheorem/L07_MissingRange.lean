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
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "像の定義により原像 a とその等式 ha を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨a, ha⟩
  Hint "直前の不一致の定理に、等式の向きを反転して適用します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorDiagonalNe f a ha.symm`。変数名は画面に合わせてください。"
  exact TextII.cantorDiagonalNe f a ha.symm

NewTheorem TextII.cantorDiagonalNe TextII.cantorMissingRange

Conclusion "対角集合は写像の像に含まれないを確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 像への所属を仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 像の定義により原像 a とその等式 ha を取り出します。 Lean：`rcases h with ⟨a, ha⟩`\n3. 得られた証明を現在の結論に適用する。 直前の不一致の定理に、等式の向きを反転して適用します。 Lean：`exact TextII.cantorDiagonalNe f a ha.symm`"
