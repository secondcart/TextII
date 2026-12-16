import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 31
Title "演習28.8：Cantorの定理と全単射の不存在"

Introduction "第21ワールドのCantorの定理を適切に再利用しましょう。今回は濃度の不等号ではなく等しくないことだけが目標です。"

/-- 演習28.8：Cantorの定理と全単射の不存在。 -/
Statement (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  Hint "全単射の存在を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "全単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "Cantorの定理は冪集合への全射を否定します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorNoSurj e e.surjective`。変数名は画面に合わせてください。"
  exact TextII.cantorNoSurj e e.surjective

NewTheorem TextII.finiteInfiniteBits

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全単射の存在を仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 全単射を取り出します。 Lean：`rcases h with ⟨e⟩`\n3. 得られた証明を現在の結論に適用する。 Cantorの定理は冪集合への全射を否定します。 Lean：`exact TextII.cantorNoSurj e e.surjective`"
