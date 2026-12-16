import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 13
Title "Cantorの定理"

Introduction "
濃度が真に小さいことは、単射の存在と全単射の不存在の二つを意味します。第18ワールドの SizeLT を再利用します。
"

/-- Cantorの定理。 -/
Statement (α : Type*) : TextII.SizeLT α (Set α) := by
  Hint (strict := true) "狭義不等式の二つの条件を示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `TextII.SizeLE {α} (Set {α})` です。単射の存在を証明済みです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorSizeLE {α}`"
  exact TextII.cantorSizeLE α
  Hint (strict := true) "全単射の不存在を証明済みです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorNoEquiv {α}`"
  exact TextII.cantorNoEquiv α

NewTheorem TextII.cantorSizeLE TextII.cantorNoEquiv

Conclusion "
### 紙の証明
各元 a を一点集合 {a} に送る写像は単射である。一方、対角集合を使うと元の集合から冪集合への全射は存在し得ない。したがって全単射もなく、冪集合の濃度が真に大きい。
"
