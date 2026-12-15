import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 7
Title "二つの集合の和：所属の逆方向"

Introduction "二つの集合の和：所属の逆方向。どの仮定が必要かを確認しながら証明しましょう。"

/-- 二つの集合の和：所属の逆方向。 -/
Statement {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  Hint "和集合の所属を存在命題に帰着します。"
  apply (hS x).mpr
  Hint "A または B のどちらに属するかで分けます。"
  rcases hx with hxA | hxB
  Hint "第一の場合は A を証人とします。"
  refine ⟨A, ?_, hxA⟩
  Hint "A が C に属することを証明します。"
  exact (hC A).mpr (Or.inl rfl)
  Hint "第二の場合は B を証人とします。"
  refine ⟨B, ?_, hxB⟩
  Hint "B が C に属することを証明します。"
  exact (hC B).mpr (Or.inr rfl)


Conclusion "二つの集合の和：所属の逆方向を証明できました。"
