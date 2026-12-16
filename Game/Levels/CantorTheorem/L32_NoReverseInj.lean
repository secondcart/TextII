import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 32
Title "発展：冪集合から元の集合への単射は存在しない"

Introduction "
すべての部分集合を元として重複なく符号化できると、すべての部分集合を復号できる全射が存在してしまいます。これは普遍集合の不存在に対応する型理論上の補足です。
"

/-- 発展：冪集合から元の集合への単射は存在しない。 -/
Statement {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  Hint (strict := true) "符号化 {i} が単射だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hi`"
  intro hi
  Hint (strict := true) "単射から復号写像の全射性を導きます。途中で使う `Function.Surjective (TextII.cantorDecode {i})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs := TextII.cantorDecodeSurj {i} {hi}`"
  have hs := TextII.cantorDecodeSurj i hi
  Hint (strict := true) "しかし、元の型から冪集合への全射は存在しません。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorNoSurj (TextII.cantorDecode {i}) {hs}`"
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs

NewTheorem TextII.cantorDecodeSurj

Conclusion "
### 証明を振り返る
冪集合から元の集合へ単射があると、符号を復号して逆向きの全射を作れます。これは対角集合を必ず取りこぼすという結論に反します。
"
