import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 24
Title "単射なら共通部分の像で等号"

Introduction "逆向きの包含では別々の入力が現れます。単射性により同じ入力だと示せます。"

/-- 単射なら共通部分の像で等号。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  Hint "双方向の包含を示します。"
  apply Set.Subset.antisymm
  Hint "前問で証明済みの包含を使います。"
  exact TextII.imageInterSubset f S T
  Hint "逆方向：二つの像の共通部分に属する y を取ります。"
  intro y hy
  Hint "二つの入力 s,t とそれぞれの所属・等号を取り出します。"
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  Hint "二つの出力は同じ y に等しいので一致します。"
  have heq : f s = f t := hsy.trans hty.symm
  Hint "単射性を使って入力の等号を得ます。"
  have hst : s = t := hf heq
  Hint "t を s に置き換えます。"
  subst t
  Hint "同じ入力 s が両方の集合に属するので証人として使います。"
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

NewTheorem TextII.imageInterSubset

Conclusion "単射性が二つの証人を一つにまとめます。"
