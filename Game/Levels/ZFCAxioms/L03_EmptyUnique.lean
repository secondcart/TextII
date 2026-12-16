import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 3
Title "外延性から空集合の一意性"

Introduction "EmptySpec E A は A が元を持たないという定義です。今回は空集合の存在ではなく、二つ存在するなら等しいことを証明します。"

/-- 外延性から空集合の一意性。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  Hint "外延性を適用して、任意の元の所属条件を比較します。"
  Hint (hidden := true) "入力例：`apply hExt A B`。変数名は画面に合わせてください。"
  apply hExt A B
  Hint "任意の対象 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "同値の二方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "まず x が A に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "A に元がないという条件と矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (hA x hx)`。変数名は画面に合わせてください。"
  exact False.elim (hA x hx)
  Hint "逆方向では x が B に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "B に元がないという条件と矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (hB x hx)`。変数名は画面に合わせてください。"
  exact False.elim (hB x hx)

NewDefinition TextII.EmptySpec

Conclusion "外延性から空集合の一意性を証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 外延性を適用して、任意の元の所属条件を比較します。 Lean：`apply hExt A B`\n2. 仮定を置くか、任意の対象を固定する。 任意の対象 x を取ります。 Lean：`intro x`\n3. 結論を構成する条件を個別に示す。 同値の二方向を証明します。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 まず x が A に属すると仮定します。 Lean：`intro hx`\n5. 得られた証明を現在の結論に適用する。 A に元がないという条件と矛盾します。 Lean：`exact False.elim (hA x hx)`\n6. 仮定を置くか、任意の対象を固定する。 逆方向では x が B に属すると仮定します。 Lean：`intro hx`\n7. 得られた証明を現在の結論に適用する。 B に元がないという条件と矛盾します。 Lean：`exact False.elim (hB x hx)`"
