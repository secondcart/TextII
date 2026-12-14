import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 37
Title "補足：逆像の像は値域との共通部分"

Introduction "逆像を取ってから像を取ると、T のうち実際に値として現れる元だけが残ります。"

/-- 補足：逆像の像は値域との共通部分。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) = T ∩ Set.range f := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  intro y
  Hint "同値の二方向を分けます。"
  constructor
  Hint "逆像の像への所属を仮定します。"
  intro h
  Hint "逆像に属する入力 x と出力の等号を取り出します。"
  rcases h with ⟨x, hx, heq⟩
  Hint "T と値域への所属を別々に示します。"
  constructor
  Hint "逆像への所属を展開します。"
  change f x ∈ T at hx
  Hint "y を f x に置き換えます。"
  rw [← heq]
  Hint "f x の所属を使います。"
  exact hx
  Hint "同じ入力が値域への所属の証人になります。"
  exact ⟨x, heq⟩
  Hint "逆方向：T と値域の共通部分への所属を仮定します。"
  intro h
  Hint "T への所属と値域の証人を取り出します。"
  rcases h with ⟨hy, ⟨x, heq⟩⟩
  Hint "x を像の証人に選びます。"
  refine ⟨x, ?_, heq⟩
  Hint "逆像への所属条件を展開します。"
  change f x ∈ T
  Hint "f x を y に書き換えます。"
  rw [heq]
  Hint "y の T への所属を使います。"
  exact hy


Conclusion "全射の場合に等号が成立する理由も、この定理から説明できます。"
