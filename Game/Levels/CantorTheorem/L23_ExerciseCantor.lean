import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 23
Title "Cantorの定理による証明"

Introduction "
二元集合を Bool で表します。false と true の二つを、それぞれ含めるかどうかで部分集合を区別できます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- Cantorの定理による証明。 -/
Statement : ¬ Nonempty (Bool ≃ Set Bool) := by
  Hint (strict := true) "全単射の不存在を Bool に特殊化します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorNoEquiv Bool`"
  exact TextII.cantorNoEquiv Bool

Conclusion "
### 紙の証明
Bool とその冪集合の間に全単射があれば、特に Bool から冪集合への全射がある。Cantor の定理はどの型にも適用でき、この全射の存在を否定する。
"
