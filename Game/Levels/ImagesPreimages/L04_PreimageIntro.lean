import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 4
Title "逆像への所属を証明する"

Introduction "像の場合と違い、存在命題の証人を選ぶ必要はありません。"

/-- 逆像への所属を証明する。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) (x : α) (hx : f x ∈ T) : x ∈ f ⁻¹' T := by
  Hint "逆像への所属を値の所属に展開します。"
  change f x ∈ T
  Hint "仮定 hx がそのまま使えます。"
  exact hx


Conclusion "逆像の定義を確認しました。"
