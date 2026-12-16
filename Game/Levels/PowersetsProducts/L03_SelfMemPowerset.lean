import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 3
Title "集合自身は冪集合の元"

Introduction "
A 自身も A の部分集合です。包含の定義に戻って証明します。

ここで示すのは `A ∈ 𝒫 A` です。
"

/-- 集合自身は冪集合の元。 -/
Statement {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  Hint (strict := true) "任意の x が {A} に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "ゴールは仮定 {hx} と一致します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 証明を振り返る
A のどの元も A に属するので、A ⊆ A です。この包含を冪集合への所属として読むと A ∈ 𝒫(A) が得られます。
"
