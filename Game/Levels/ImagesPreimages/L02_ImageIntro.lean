import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 2
Title "像への所属を証明する"

Introduction "入力 x が S に属するなら、出力 f x は S の像に属します。"

/-- 像への所属を証明する。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  Hint "像の所属を存在命題に展開します。"
  change ∃ a ∈ S, f a = f x
  Hint "証人を x に選び、所属と等号の二つのゴールを作ります。"
  refine ⟨x, ?_, ?_⟩
  Hint "x が S に属することは仮定 hx です。"
  exact hx
  Hint "f x = f x を証明します。"
  rfl


Conclusion "証人、所属、出力の等号をそろえます。"
