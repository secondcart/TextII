import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 20
Title "冪集合の階層をさらに進める"

Introduction "
型 α に仮定を置かない定理は、α 自体が冪集合のときにも適用できます。任意の候補より大きな濃度を一つ作りましょう。

ここで示すのは `TextII.SizeLT (Set (Set α)) (Set (Set (Set α)))` です。
"

/-- 冪集合の階層をさらに進める。 -/
Statement (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  Hint (strict := true) "元の型として二重の冪集合を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorStrict (Set (Set {α}))`"
  exact TextII.cantorStrict (Set (Set α))

Conclusion "
### 証明を振り返る
冪集合を繰り返し取るたびに、直前の集合の濃度を真に超えます。この操作には有限回で止まる最大の段階はありません。
"
