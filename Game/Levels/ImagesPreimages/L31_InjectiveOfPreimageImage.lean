import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 31
Title "すべての像の逆像の等号から単射性"

Introduction "演習15.4の解答にある逆方向です。すべての部分集合について等号が成立するという仮定を、一点集合に適用します。"

/-- すべての像の逆像の等号から単射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  Hint "二つの入力と出力の等号を仮定します。"
  intro a b hab
  Hint "a を証人にすると b は a の一点集合の像の逆像に属します。"
  have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩
  Hint "すべての集合についての等号を a の一点集合に適用します。"
  rw [h {a}] at hb
  Hint "b = a の向きを逆にして a = b を得ます。"
  exact (Set.mem_singleton_iff.mp hb).symm


Conclusion "集合の等号による単射性の特徴付けができました。"
