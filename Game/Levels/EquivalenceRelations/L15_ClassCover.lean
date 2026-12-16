import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 15
Title "分割の準備：同値類で全体を覆う"

Introduction "
任意の x がどれかのブロックに入ることを示します。候補の集合を選ぶと、同値類の一つであることと x を含むことの二つが残ります。
"

/-- 分割の準備：同値類で全体を覆う。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  Hint (strict := true) "{x} を代表元とする同値類を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.eqClass {R} {x}, ?_, ?_⟩`"
  refine ⟨TextII.eqClass R x, ?_, ?_⟩
  Hint (strict := true) "選んだ集合が同値類全体の集合に属することを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{x}, rfl⟩`"
  exact ⟨x, rfl⟩
  Hint (strict := true) "反射性より {x} は選んだ集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.refl {x}`"
  exact h.refl x

Conclusion "
### 紙の証明
x 自身を代表元とする同値類を選びます。これは定義から同値類全体に属し、反射性から x を含みます。どの x でも同じ選び方ができるので全体を覆います。
"
