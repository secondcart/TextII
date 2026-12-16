import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 16
Title "限定されたRussellの条件"

Introduction "
出発点 A に限定すると、R への所属は A への所属と自己所属の否定の連言になります。R の存在は hR を通じて仮定します。
"

/-- 限定されたRussellの条件。 -/
Statement {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  Hint (strict := true) "条件を任意の {x} に適用します。右辺には {A} への所属が加わっています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hR} {x}`"
  exact hR x

NewDefinition TextII.BoundedRussellSpec

Conclusion "
### 証明を振り返る
出発点を A に限定すると、R に入るには自己所属しないことに加え、A の元であることも必要です。この追加条件が自己代入の結果を変えます。
"
