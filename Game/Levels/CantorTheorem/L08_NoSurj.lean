import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 8
Title "定理21.1前半：冪集合への全射は存在しない"

Introduction "任意の型と任意の写像について証明します。有限性、無限性、非空性、排中律は仮定していません。"

/-- 定理21.1前半：冪集合への全射は存在しない。 -/
Statement {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  Hint "全射であると仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint "全射なら対角集合にも原像 d が存在するはずです。"
  Hint (hidden := true) "入力例：`rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩`。変数名は画面に合わせてください。"
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  Hint "対角集合は f d と一致しないため矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorDiagonalNe f d hd.symm`。変数名は画面に合わせてください。"
  exact TextII.cantorDiagonalNe f d hd.symm


Conclusion "定理21.1前半：冪集合への全射は存在しないを確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全射であると仮定します。 Lean：`intro hf`\n2. 仮定を分解し、必要な証人や条件を取り出す。 全射なら対角集合にも原像 d が存在するはずです。 Lean：`rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩`\n3. 得られた証明を現在の結論に適用する。 対角集合は f d と一致しないため矛盾します。 Lean：`exact TextII.cantorDiagonalNe f d hd.symm`"
