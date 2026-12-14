import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 23
Title "像と共通部分：常に成立する包含"

Introduction "共通部分から出発すると、一つの入力が両方の集合に属します。"

/-- 像と共通部分：常に成立する包含。 -/
Statement {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  Hint "左辺の任意の元 y と所属の仮定を取ります。"
  intro y hy
  Hint "出力 y を与える共通部分の入力 x を取り出します。"
  rcases hy with ⟨x, hx, heq⟩
  Hint "S の像と T の像への所属を別々に示します。"
  constructor
  Hint "x は S に属するので同じ証人が使えます。"
  exact ⟨x, hx.1, heq⟩
  Hint "x は T にも属するので同じ証人が使えます。"
  exact ⟨x, hx.2, heq⟩


Conclusion "二つの像で同じ証人を再利用できることが包含の理由です。"
