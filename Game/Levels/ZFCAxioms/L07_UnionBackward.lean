import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 7
Title "二つの集合の和：所属の逆方向"

Introduction "
A と B をまず一つの対にまとめてから、その元の中身を集めます。和集合と冪集合では、元を一段下りるのか、部分集合を一つの元と見るのかが違います。

和集合の所属を存在命題に帰着します。
"

/-- 二つの集合の和：所属の逆方向。 -/
Statement {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  Hint (strict := true) "和集合の所属を存在命題に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply ({hS} {x}).mpr`"
  apply (hS x).mpr
  Hint (strict := true) "{A} または {B} のどちらに属するかで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with hxA | hxB`"
  rcases hx with hxA | hxB
  Hint (strict := true) "第一の場合は {A} を証人とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{A}, ?_, {hxA}⟩`"
  refine ⟨A, ?_, hxA⟩
  Hint (strict := true) "{A} が {C} に属することを証明します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hC} {A}).mpr (Or.inl rfl)`"
  exact (hC A).mpr (Or.inl rfl)
  Hint (strict := true) "第二の場合は {B} を証人とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{B}, ?_, {hxB}⟩`"
  refine ⟨B, ?_, hxB⟩
  Hint (strict := true) "{B} が {C} に属することを証明します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hC} {B}).mpr (Or.inr rfl)`"
  exact (hC B).mpr (Or.inr rfl)

Conclusion "
### 証明を振り返る
どちらか一方の集合に属すれば、その集合を対の中の証人として選べます。これで対の和集合への所属が得られます。
"
