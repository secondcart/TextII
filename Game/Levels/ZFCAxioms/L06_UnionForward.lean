import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 6
Title "二つの集合の和：所属の順方向"

Introduction "二つの集合の和：所属の順方向。どの仮定が必要かを確認しながら証明しましょう。"

/-- 二つの集合の和：所属の順方向。 -/
Statement {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  Hint "和集合の所属条件から、x が属する対象 D を取り出します。"
  rcases (hS x).mp hx with ⟨D, hDC, hxD⟩
  Hint "D は A または B です。"
  rcases (hC D).mp hDC with hDA | hDB
  Hint "第一の場合は A への所属を示します。"
  left
  Hint "D を A に置き換えます。"
  rw [hDA] at hxD
  Hint "得られた所属を使います。"
  exact hxD
  Hint "第二の場合は B への所属を示します。"
  right
  Hint "D を B に置き換えます。"
  rw [hDB] at hxD
  Hint "得られた所属を使います。"
  exact hxD


Conclusion "二つの集合の和：所属の順方向を証明できました。"
