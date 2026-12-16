import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 19
Title "冪集合をもう一度取ると濃度は増える"

Introduction "
型 α に仮定を置かない定理は、α 自体が冪集合のときにも適用できます。任意の候補より大きな濃度を一つ作りましょう。

ここで示すのは `TextII.SizeLT (Set α) (Set (Set α))` です。
"

/-- 冪集合をもう一度取ると濃度は増える。 -/
Statement (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  Hint (strict := true) "Cantorの定理で元の型を Set {α} とします。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorStrict (Set {α})`"
  exact TextII.cantorStrict (Set α)

Conclusion "
### 証明を振り返る
冪集合もまた一つの集合なので、そこにもう一度 Cantor の定理を適用できます。部分集合の族を集めると、濃度はもう一段大きくなります。
"
