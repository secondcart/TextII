import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 22
Title "二元集合から冪集合への単射"

Introduction "
二元集合を Bool で表します。false と true の二つを、それぞれ含めるかどうかで部分集合を区別できます。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。
"

/-- 二元集合から冪集合への単射。 -/
Statement : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  Hint (strict := true) "一元集合への写像の一般定理を二元集合 Bool に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorSingletonInj`"
  exact TextII.cantorSingletonInj

NewTheorem TextII.cantorSingletonInj

Conclusion "
### 紙の証明
false と true の行き先はそれぞれの一点集合である。二つの一点集合が等しければ、一方の唯一の元は他方にも入るので元が一致する。よってこの写像は単射である。
"
