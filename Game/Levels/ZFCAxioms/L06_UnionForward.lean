import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 6
Title "二つの集合の和：所属の順方向"

Introduction "
A と B をまず一つの対にまとめてから、その元の中身を集めます。和集合と冪集合では、元を一段下りるのか、部分集合を一つの元と見るのかが違います。

D は A または B です。
"

/-- 二つの集合の和：所属の順方向。 -/
Statement {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  Hint (strict := true) "和集合の所属条件から、{x} が属する対象 D を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hS} {x}).mp {hx} with ⟨D, hDC, hxD⟩`"
  rcases (hS x).mp hx with ⟨D, hDC, hxD⟩
  Hint (strict := true) "{D} は {A} または {B} です。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hC} {D}).mp {hDC} with hDA | hDB`"
  rcases (hC D).mp hDC with hDA | hDB
  Hint (strict := true) "第一の場合は {A} への所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "{D} を {A} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hDA}] at {hxD}`"
  rw [hDA] at hxD
  Hint (strict := true) "目標は `{E} {x} {A}` です。得られた所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hxD}`"
  exact hxD
  Hint (strict := true) "第二の場合は {B} への所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "{D} を {B} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hDB}] at {hxD}`"
  rw [hDB] at hxD
  Hint (strict := true) "目標は `{E} {x} {B}` です。得られた所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hxD}`"
  exact hxD

Conclusion "
### 証明を振り返る
対の和集合に入る元には、それを含む集合が対の中にあります。その集合は指定した二集合のいずれかなので、片方への所属が従います。
"
