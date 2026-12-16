import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 4
Title "一点集合が冪集合に属する条件"

Introduction "
a 一つからなる集合が A の部分集合であることと、a が A に属することは同値です。

途中で `x = a` が分かると、どの条件に使えるでしょうか。
"

/-- 一点集合が冪集合に属する条件。 -/
Statement {α : Type*} (A : Set α) (a : α) : ({a} : Set α) ∈ Set.powerset A ↔ a ∈ A := by
  Hint (strict := true) "同値を二方向に分けます。最初は `\{{a}} ∈ 𝒫 {A} → {a} ∈ {A}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "一点集合が {A} の部分集合であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{a} がその一点集合に属することを示せば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "一点集合への所属は {a} = {a} と同値です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_singleton_iff.mpr rfl`"
  exact Set.mem_singleton_iff.mpr rfl
  Hint (strict := true) "逆方向では {a} ∈ {A} が仮定です。"
  Hint (hidden := true) (strict := true) "入力例　`intro ha`"
  intro ha
  Hint (strict := true) "一点集合の任意の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "一点集合への所属から {x} = {a} を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {x} = {a} := Set.mem_singleton_iff.mp {hx}`"
  have heq : x = a := Set.mem_singleton_iff.mp hx
  Hint (strict := true) "{x} を {a} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "目標 {a} ∈ {A} は仮定 {ha} です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha

Conclusion "
### 証明を振り返る
一点集合の元は a だけです。したがって {a} の全要素が A に入るための必要十分条件は a ∈ A です。
"
