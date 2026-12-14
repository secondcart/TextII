import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 36
Title "全射なら逆像の像は元の集合"

Introduction "全射なら終域に到達できない元がないので、逆像の像で元の集合に戻れます。"

/-- 全射なら逆像の像は元の集合。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  Hint "双方向の包含を証明します。"
  apply Set.Subset.antisymm
  Hint "演習15.5-Aの一般定理を使います。"
  exact TextII.imagePreimageSubset f T
  Hint "逆方向：T に属する任意の出力 y を取ります。"
  intro y hy
  Hint "全射性から y を与える入力 x を得ます。"
  rcases hf y with ⟨x, heq⟩
  Hint "x を像の証人に選び、逆像への所属を残します。"
  refine ⟨x, ?_, heq⟩
  Hint "逆像への所属を展開します。"
  change f x ∈ T
  Hint "f x を y に書き換えます。"
  rw [heq]
  Hint "y の所属を使います。"
  exact hy

NewTheorem TextII.imagePreimageSubset

Conclusion "像の逆像には単射性、逆像の像には全射性が関係します。"
