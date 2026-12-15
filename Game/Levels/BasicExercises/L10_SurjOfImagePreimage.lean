import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 10
Title "演習28.4-C：像と逆像の等式から全射性"

Introduction "演習28.3では一元集合を使いましたが、全射性には終域全体を選ぶと便利です。"

/-- 演習28.4-C：像と逆像の等式から全射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  Hint "終域の任意の元を取ります。"
  intro y
  Hint "終域全体には任意の元が属します。"
  have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y
  Hint "全称命題を終域全体に適用します。"
  rw [← h Set.univ] at hy
  Hint "像への所属から原像を取ります。"
  rcases hy with ⟨x, _, hxy⟩
  Hint "全射性の証人を示します。"
  exact ⟨x, hxy⟩

NewTheorem TextII.reviewImagePreimageOfSurj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
