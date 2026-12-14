import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 32
Title "演習15.5-A：逆像の像からの包含"

Introduction "演習15.4とは操作の順序が反対です。今度は終域の部分集合から始めます。"

/-- 演習15.5-A：逆像の像からの包含。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  Hint "逆像の像に属する任意の出力 y を取ります。"
  intro y hy
  Hint "逆像に属する入力 x と出力の等号を得ます。"
  rcases hy with ⟨x, hx, heq⟩
  Hint "逆像の所属を展開します。"
  change f x ∈ T at hx
  Hint "f x を y に書き換えます。"
  rw [heq] at hx
  Hint "y が T に属することが得られました。"
  exact hx


Conclusion "逆像の像は元の集合より大きくなりません。"
