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
  intro hf
  Hint "全射なら対角集合にも原像 d が存在するはずです。"
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  Hint "対角集合は f d と一致しないため矛盾します。"
  exact TextII.cantorDiagonalNe f d hd.symm


Conclusion "定理21.1前半：冪集合への全射は存在しないを確認しました。"
