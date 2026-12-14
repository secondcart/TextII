import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 5
Title "逆写像による像と逆像"

Introduction "前回の両側の逆写像の条件を使います。逆像そのものは全単射性なしに定義できますが、逆写像があればその像と一致します。"

/-- 逆写像による像と逆像。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "定義域の任意の入力 x を取ります。"
  intro x
  Hint "左辺は逆像、右辺は逆写像による像の所属です。"
  change f x ∈ T ↔ ∃ y ∈ T, g y = x
  Hint "同値の二方向を分けます。"
  constructor
  Hint "f x が T に属すると仮定します。"
  intro hx
  Hint "像の証人に f x を選びます。"
  refine ⟨f x, hx, ?_⟩
  Hint "左逆写像の条件で g (f x) = x を示します。"
  exact hl x
  Hint "逆方向：逆写像による像への所属を仮定します。"
  intro h
  Hint "証人 y と所属 hy、等号 hgy を取り出します。"
  rcases h with ⟨y, hy, hgy⟩
  Hint "x を g y に置き換え、右逆写像の条件で f (g y) を y に戻します。"
  rw [← hgy, hr y]
  Hint "y が T に属することを使います。"
  exact hy


Conclusion "同じ記号を使う理由を、二つの逆写像の条件から説明できました。"
