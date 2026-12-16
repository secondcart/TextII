import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 7
Title "演習28.3-C：像の共通部分と単射性の必要十分条件"

Introduction "二方向で何を仮定し何を示すのかを確認します。"

/-- 演習28.3-C：像の共通部分と単射性の必要十分条件。 -/
Statement {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  Hint "二方向の含意に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "集合の等式から単射性を得る補助定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.injOfImageInter f`。変数名は画面に合わせてください。"
  exact TextII.injOfImageInter f
  Hint "単射性と任意の二集合を取ります。"
  Hint (hidden := true) "入力例：`intro hf S T`。変数名は画面に合わせてください。"
  intro hf S T
  Hint "単射性から等号を得る補助定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.reviewImageInterOfInj f hf S T`。変数名は画面に合わせてください。"
  exact TextII.reviewImageInterOfInj f hf S T

NewTheorem TextII.injOfImageInter

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二方向の含意に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 集合の等式から単射性を得る補助定理を使います。 Lean：`exact TextII.injOfImageInter f`\n3. 仮定を置くか、任意の対象を固定する。 単射性と任意の二集合を取ります。 Lean：`intro hf S T`\n4. 得られた証明を現在の結論に適用する。 単射性から等号を得る補助定理を使います。 Lean：`exact TextII.reviewImageInterOfInj f hf S T`"
