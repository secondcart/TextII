import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 7
Title "二つの集合の和：所属の逆方向"

Introduction "二つの集合の和：所属の逆方向。どの仮定が必要かを確認しながら証明しましょう。"

/-- 二つの集合の和：所属の逆方向。 -/
Statement {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  Hint "和集合の所属を存在命題に帰着します。"
  Hint (hidden := true) "入力例：`apply (hS x).mpr`。変数名は画面に合わせてください。"
  apply (hS x).mpr
  Hint "A または B のどちらに属するかで分けます。"
  Hint (hidden := true) "入力例：`rcases hx with hxA | hxB`。変数名は画面に合わせてください。"
  rcases hx with hxA | hxB
  Hint "第一の場合は A を証人とします。"
  Hint (hidden := true) "入力例：`refine ⟨A, ?_, hxA⟩`。変数名は画面に合わせてください。"
  refine ⟨A, ?_, hxA⟩
  Hint "A が C に属することを証明します。"
  Hint (hidden := true) "入力例：`exact (hC A).mpr (Or.inl rfl)`。変数名は画面に合わせてください。"
  exact (hC A).mpr (Or.inl rfl)
  Hint "第二の場合は B を証人とします。"
  Hint (hidden := true) "入力例：`refine ⟨B, ?_, hxB⟩`。変数名は画面に合わせてください。"
  refine ⟨B, ?_, hxB⟩
  Hint "B が C に属することを証明します。"
  Hint (hidden := true) "入力例：`exact (hC B).mpr (Or.inr rfl)`。変数名は画面に合わせてください。"
  exact (hC B).mpr (Or.inr rfl)


Conclusion "二つの集合の和：所属の逆方向を証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 和集合の所属を存在命題に帰着します。 Lean：`apply (hS x).mpr`\n2. 仮定を分解し、必要な証人や条件を取り出す。 A または B のどちらに属するかで分けます。 Lean：`rcases hx with hxA | hxB`\n3. 現在のゴールに対応する証明操作を行う。 第一の場合は A を証人とします。 Lean：`refine ⟨A, ?_, hxA⟩`\n4. 得られた証明を現在の結論に適用する。 A が C に属することを証明します。 Lean：`exact (hC A).mpr (Or.inl rfl)`\n5. 現在のゴールに対応する証明操作を行う。 第二の場合は B を証人とします。 Lean：`refine ⟨B, ?_, hxB⟩`\n6. 得られた証明を現在の結論に適用する。 B が C に属することを証明します。 Lean：`exact (hC B).mpr (Or.inr rfl)`"
