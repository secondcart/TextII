import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 22
Title "Bool から冪集合への単射"

Introduction "
`Bool` の二つの入力をそれぞれ一点集合に送ったとき、出力を見れば元の入力を区別できますか。

第10問では入力の型が何であってもよい形で、この問題を扱いました。
"

/-- Bool から冪集合への単射。 -/
Statement : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  Hint "一点集合への写像の単射性はすでに示しました。ゴールから入力の型を読み取れるので、定理だけを渡せます。"
  Hint (hidden := true) "入力例　`exact TextII.cantorSingletonInj`"
  exact TextII.cantorSingletonInj

NewTheorem TextII.cantorSingletonInj TextII.cantorNoGreatestSize

Conclusion "
### 紙の証明
`false` と `true` はそれぞれ `{false}` と `{true}` に写ります。二つの一点集合が等しければ、一方の唯一の元は他方にも属するので、入力が一致します。よってこの写像は単射です。
"
