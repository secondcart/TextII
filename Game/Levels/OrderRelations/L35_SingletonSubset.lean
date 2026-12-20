import Game.Topics.OrderRelations

World "OrderRelations"
Level 35
Title "一点集合を冪集合の元にする"

Introduction "
次の問題で、冪集合の中の二つの元を比較します。準備として、`a ∈ X` から `{a} ∈ 𝒫 X` を導きましょう。所属記号の左に置くものが元 a から一点集合に変わることに注目してください。
"

/-- 一点集合を冪集合の元にする。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  Hint "一点集合の任意の元を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "一点集合の所属条件から {x} を {a} に置き換えるための等号を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {x} = {a} := Set.mem_singleton_iff.mp {hx}`"
  have heq : x = a := Set.mem_singleton_iff.mp hx
  Hint "{x} を {a} に置き換えます。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "{a} が {X} に属する仮定を使います。"
  Hint (hidden := true) "入力例　`exact {ha}`"
  exact ha

NewTheorem TextII.powersetLeast

Conclusion "
### 紙の証明
`{a} ∈ 𝒫 X` は `{a} ⊆ X` と同じ条件です。`{a}` の任意の元は a に等しく、仮定より a は X の元です。したがってこの包含が成り立ちます。
"
