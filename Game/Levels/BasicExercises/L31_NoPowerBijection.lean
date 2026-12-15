import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 31
Title "演習28.8：Cantorの定理と全単射の不存在"

Introduction "第21ワールドのCantorの定理を適切に再利用しましょう。今回は濃度の不等号ではなく等しくないことだけが目標です。"

/-- 演習28.8：Cantorの定理と全単射の不存在。 -/
Statement (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  Hint "全単射の存在を仮定します。"
  intro h
  Hint "全単射を取り出します。"
  rcases h with ⟨e⟩
  Hint "Cantorの定理は冪集合への全射を否定します。"
  exact TextII.cantorNoSurj e e.surjective

NewTheorem TextII.finiteInfiniteBits

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
