import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 32
Title "発展：冪集合から元の集合への単射は存在しない"

Introduction "すべての部分集合を元として重複なく符号化できると、すべての部分集合を復号できる全射が存在してしまいます。これは普遍集合の不存在に対応する型理論上の補足です。"

/-- 発展：冪集合から元の集合への単射は存在しない。 -/
Statement {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  Hint "符号化 i が単射だと仮定します。"
  intro hi
  Hint "単射から復号写像の全射性を導きます。"
  have hs := TextII.cantorDecodeSurj i hi
  Hint "しかし、元の型から冪集合への全射は存在しません。"
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs

NewTheorem TextII.cantorDecodeSurj

Conclusion "発展：冪集合から元の集合への単射は存在しないを確認しました。"
