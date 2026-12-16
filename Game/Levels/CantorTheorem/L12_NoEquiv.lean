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
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "Nonempty の証明から全単射 e を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "全単射は全射なので、定理21.1の前半に矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorNoSurj e e.surjective`。変数名は画面に合わせてください。"
  exact TextII.cantorNoSurj e e.surjective

NewTheorem TextII.cantorNoSurj

Conclusion "冪集合との全単射は存在しないを確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全単射が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 Nonempty の証明から全単射 e を取り出します。 Lean：`rcases h with ⟨e⟩`\n3. 得られた証明を現在の結論に適用する。 全単射は全射なので、定理21.1の前半に矛盾します。 Lean：`exact TextII.cantorNoSurj e e.surjective`"
