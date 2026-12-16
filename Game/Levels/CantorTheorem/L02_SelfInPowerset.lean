import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 2
Title "集合は自身の冪集合に属する"

Introduction "
写像 f が元 a に部分集合 f(a) を割り当てます。対角集合 D は、a 自身が f(a) に入らないような a を集めた集合です。

ここで示すのは `A ∈ 𝒫 A` です。
"

/-- 集合は自身の冪集合に属する。 -/
Statement {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  Hint (strict := true) "任意の元 x と所属の証明 hx を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "同じ所属条件がゴールなので {hx} を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 証明を振り返る
A は自身の部分集合なので、A はその冪集合に属します。ここで所属先は A から新しく作った集合です。
"
