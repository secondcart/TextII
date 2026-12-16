import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 6
Title "二つの集合の和：所属の順方向"

Introduction "二つの集合の和：所属の順方向。どの仮定が必要かを確認しながら証明しましょう。"

/-- 二つの集合の和：所属の順方向。 -/
Statement {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  Hint "和集合の所属条件から、x が属する対象 D を取り出します。"
  Hint (hidden := true) "入力例：`rcases (hS x).mp hx with ⟨D, hDC, hxD⟩`。変数名は画面に合わせてください。"
  rcases (hS x).mp hx with ⟨D, hDC, hxD⟩
  Hint "D は A または B です。"
  Hint (hidden := true) "入力例：`rcases (hC D).mp hDC with hDA | hDB`。変数名は画面に合わせてください。"
  rcases (hC D).mp hDC with hDA | hDB
  Hint "第一の場合は A への所属を示します。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "D を A に置き換えます。"
  Hint (hidden := true) "入力例：`rw [hDA] at hxD`。変数名は画面に合わせてください。"
  rw [hDA] at hxD
  Hint "得られた所属を使います。"
  Hint (hidden := true) "入力例：`exact hxD`。変数名は画面に合わせてください。"
  exact hxD
  Hint "第二の場合は B への所属を示します。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "D を B に置き換えます。"
  Hint (hidden := true) "入力例：`rw [hDB] at hxD`。変数名は画面に合わせてください。"
  rw [hDB] at hxD
  Hint "得られた所属を使います。"
  Hint (hidden := true) "入力例：`exact hxD`。変数名は画面に合わせてください。"
  exact hxD


Conclusion "二つの集合の和：所属の順方向を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 和集合の所属条件から、x が属する対象 D を取り出します。 Lean：`rcases (hS x).mp hx with ⟨D, hDC, hxD⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 D は A または B です。 Lean：`rcases (hC D).mp hDC with hDA | hDB`\n3. 選言の左側を示す。 第一の場合は A への所属を示します。 Lean：`left`\n4. 等式または同値を用いて書き換える。 D を A に置き換えます。 Lean：`rw [hDA] at hxD`\n5. 得られた証明を現在の結論に適用する。 得られた所属を使います。 Lean：`exact hxD`\n6. 選言の右側を示す。 第二の場合は B への所属を示します。 Lean：`right`\n7. 等式または同値を用いて書き換える。 D を B に置き換えます。 Lean：`rw [hDB] at hxD`\n8. 得られた証明を現在の結論に適用する。 得られた所属を使います。 Lean：`exact hxD`"
