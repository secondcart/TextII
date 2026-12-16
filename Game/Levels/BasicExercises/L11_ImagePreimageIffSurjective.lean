import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 11
Title "演習28.4-D：像と逆像の等式と全射性の必要十分条件"

Introduction "必要十分条件をまとめます。"

/-- 演習28.4-D：像と逆像の等式と全射性の必要十分条件。 -/
Statement {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  Hint "二方向を示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "等式から全射性を得ます。"
  Hint (hidden := true) "入力例：`exact TextII.surjOfImagePreimage f`。変数名は画面に合わせてください。"
  exact TextII.surjOfImagePreimage f
  Hint "全射性と任意の集合を取ります。"
  Hint (hidden := true) "入力例：`intro hf T`。変数名は画面に合わせてください。"
  intro hf T
  Hint "全射性から等式を得ます。"
  Hint (hidden := true) "入力例：`exact TextII.reviewImagePreimageOfSurj f hf T`。変数名は画面に合わせてください。"
  exact TextII.reviewImagePreimageOfSurj f hf T

NewTheorem TextII.surjOfImagePreimage

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二方向を示します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 等式から全射性を得ます。 Lean：`exact TextII.surjOfImagePreimage f`\n3. 仮定を置くか、任意の対象を固定する。 全射性と任意の集合を取ります。 Lean：`intro hf T`\n4. 得られた証明を現在の結論に適用する。 全射性から等式を得ます。 Lean：`exact TextII.reviewImagePreimageOfSurj f hf T`"
