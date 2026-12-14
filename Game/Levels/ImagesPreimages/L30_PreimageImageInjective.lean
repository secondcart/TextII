import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 30
Title "単射なら像の逆像は元の集合"

Introduction "単射の場合は余計な入力が追加されません。"

/-- 単射なら像の逆像は元の集合。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  Hint "双方向の包含を証明します。"
  apply Set.Subset.antisymm
  Hint "像の逆像に属する任意の入力 x を取ります。"
  intro x hx
  Hint "逆像の所属条件を展開します。"
  change f x ∈ f '' S at hx
  Hint "S に属し f x と同じ値を与える入力 s を取り出します。"
  rcases hx with ⟨s, hs, heq⟩
  Hint "単射性から入力の等号を得ます。"
  have he : s = x := hf heq
  Hint "x を s に書き換えます。"
  rw [← he]
  Hint "s の所属を使います。"
  exact hs
  Hint "逆方向は演習15.4-Aの一般定理です。"
  exact TextII.subsetPreimageImage f S

NewTheorem TextII.subsetPreimageImage

Conclusion "単射性が像の逆像の等号を保証します。"
