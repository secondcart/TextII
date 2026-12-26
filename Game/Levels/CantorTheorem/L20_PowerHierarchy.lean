import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 20
Title "冪集合の階層をさらに進める"

Introduction "
第19問の右辺を次の出発点にすると、今度は何を一つの元として扱いますか。

`Set` の内側から順に、元、部分集合、部分集合の族と読みましょう。
"

/-- 冪集合の階層をさらに進める。 -/
Statement (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  Hint "第19問で右辺にあった、`Set` が二重になった型に Cantor の定理を使います。"
  Hint (hidden := true) "入力例　`exact TextII.cantorStrict (Set (Set {α}))`"
  exact TextII.cantorStrict (Set (Set α))

Conclusion "
### 証明を振り返る
今度は部分集合の族を一つの元として、その族を集めた集合を考えました。第13問の定理は出発点の型を選ばないので、何回繰り返しても次の段階で濃度が真に増えます。
"
