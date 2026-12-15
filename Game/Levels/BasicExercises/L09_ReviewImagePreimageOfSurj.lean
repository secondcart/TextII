import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 9
Title "演習28.4-B：全射なら等式が成立"

Introduction "全射性は逆方向の包含に必要です。"

/-- 演習28.4-B：全射なら等式が成立。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  Hint "相互包含に分けます。"
  apply Set.Subset.antisymm
  Hint "先ほどの包含を使います。"
  exact TextII.reviewImagePreimageSubset f T
  Hint "逆方向の元を取ります。"
  intro y hy
  Hint "全射性で原像を選びます。"
  rcases hf y with ⟨x, hxy⟩
  Hint "像の所属を示す証人にします。"
  refine ⟨x, ?_, hxy⟩
  Hint "逆像の所属を展開します。"
  change f x ∈ T
  Hint "原像の値を書き換えます。"
  rw [hxy]
  Hint "元の所属条件です。"
  exact hy

NewTheorem TextII.reviewImagePreimageSubset

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
