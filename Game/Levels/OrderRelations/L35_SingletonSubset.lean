import Game.Topics.OrderRelations

World "OrderRelations"
Level 35
Title "一点集合の包含の補助定理"

Introduction "
冪集合の元は部分集合です。ここでの「以下」を包含と読み替え、空集合・全体集合・一点集合の位置を比べてみましょう。

一点集合が冪集合に属する条件を復習します。
"

/-- 一点集合の包含の補助定理。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  Hint (strict := true) "一点集合の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "元が {a} に等しいことを取り出します。途中で使う `{x} = {a}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {x} = {a} := Set.mem_singleton_iff.mp {hx}`"
  have heq : x = a := Set.mem_singleton_iff.mp hx
  Hint (strict := true) "{x} を {a} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "{a} が {X} に属する仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha

NewTheorem TextII.powersetLeast

Conclusion "
### 紙の証明
集合 {a} が X の冪集合に属するには、{a} が X の部分集合であればよい。{a} の任意の元は a に等しく、仮定から a は X の元なので、この包含が成り立つ。
"
