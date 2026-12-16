import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 31
Title "Cantorの定理と全単射の不存在"

Introduction "
第21ワールドのCantorの定理を適切に再利用しましょう。今回は濃度の不等号ではなく等しくないことだけが目標です。
"

/-- Cantorの定理と全単射の不存在。 -/
Statement (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  Hint (strict := true) "全単射の存在を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "Cantorの定理は冪集合への全射を否定します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorNoSurj {e} {e}.surjective`"
  exact TextII.cantorNoSurj e e.surjective

NewTheorem TextII.finiteInfiniteBits

Conclusion "
### 紙の証明
仮に集合とその冪集合の間に全単射があるとすると、その写像は特に全射である。しかし Cantor の対角集合は必ずその像から漏れる。よって全単射は存在しない。
"
