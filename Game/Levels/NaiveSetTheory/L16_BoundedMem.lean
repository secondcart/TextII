import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 16
Title "限定されたRussellの条件"

Introduction "出発点 A に限定すると、R への所属は A への所属と自己所属の否定の連言になります。R の存在は hR を通じて仮定します。"

/-- 限定されたRussellの条件。 -/
Statement {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  Hint "条件を任意の x に適用します。右辺には A への所属が加わっています。"
  Hint (hidden := true) "入力例：`exact hR x`。変数名は画面に合わせてください。"
  exact hR x

NewDefinition TextII.BoundedRussellSpec

Conclusion "限定されたRussellの条件を証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 条件を任意の x に適用します。右辺には A への所属が加わっています。 Lean：`exact hR x`"
