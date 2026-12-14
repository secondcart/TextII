import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 22
Title "像と和集合"

Introduction "像の場合は存在量化と選言を組み替えます。逆像の場合と違い、定義を展開するだけでは終わりません。"

/-- 像と和集合。 -/
Statement {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  intro y
  Hint "像と和集合への所属条件を展開します。"
  change (∃ x, (x ∈ S ∨ x ∈ T) ∧ f x = y) ↔ (∃ s ∈ S, f s = y) ∨ (∃ t ∈ T, f t = y)
  Hint "同値の二方向を分けます。"
  constructor
  Hint "左から右：和集合の像への所属を仮定します。"
  intro h
  Hint "入力 x と所属・出力の等号を取り出します。"
  rcases h with ⟨x, hx, heq⟩
  Hint "x が S に属する場合と T に属する場合に分けます。"
  rcases hx with hs | ht
  Hint "S の像への所属を示します。"
  left
  Hint "同じ入力を証人に使います。"
  exact ⟨x, hs, heq⟩
  Hint "T の像への所属を示します。"
  right
  Hint "同じ入力を証人に使います。"
  exact ⟨x, ht, heq⟩
  Hint "逆方向：S の像か T の像への所属を仮定します。"
  intro h
  Hint "どちらの像に属するかで場合分けし、入力を取り出します。"
  rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩
  Hint "s は S に属するので和集合にも属します。"
  exact ⟨s, Or.inl hs, heq⟩
  Hint "t は T に属するので和集合にも属します。"
  exact ⟨t, Or.inr ht, heq⟩


Conclusion "任意の写像で和集合の像は像の和集合と一致します。"
