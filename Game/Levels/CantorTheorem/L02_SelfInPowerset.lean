import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 2
Title "集合は自身の冪集合に属する"

Introduction "
第1問の `B` に `A` 自身を入れると、どんな包含関係になりますか。

`A ∈ 𝒫 A` で右辺の元になるのは集合です。`x ∈ A` で左辺に置く元との違いに注意しましょう。
"

/-- 集合は自身の冪集合に属する。 -/
Statement {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  Hint "包含を示すため、左辺の集合の元と、そこに属する証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "右辺にも同じ集合が現れます。今受け取った {hx} で所属を示せます。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 証明を振り返る
`x ∈ A` なら当然 `x ∈ A` です。これで `A ⊆ A` が分かり、`A ∈ 𝒫 A` が従います。空集合も自身の部分集合です。
"
