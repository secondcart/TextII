import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 23
Title "像と共通部分：常に成立する包含"

Introduction "
第22問の和集合を共通部分に替えます。S と T の両方に入る入力から得た出力を、二つの像で別々に説明するには、何個の入力が必要でしょうか。
"

/-- 像と共通部分：常に成立する包含。 -/
Statement {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  Hint "左辺の任意の元 y と所属の仮定を取ります。"
  Hint (hidden := true) "入力例　`intro y hy`"
  intro y hy
  Hint "出力 {y} を与える共通部分の入力 x を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨x, hx, heq⟩`"
  rcases hy with ⟨x, hx, heq⟩
  Hint "{S} の像と {T} の像への所属を別々に示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{x} は {S} に属するので同じ証人が使えます。"
  Hint (hidden := true) "入力例　`exact ⟨{x}, {hx}.1, {heq}⟩`"
  exact ⟨x, hx.1, heq⟩
  Hint "{x} は {T} にも属するので同じ証人が使えます。"
  Hint (hidden := true) "入力例　`exact ⟨{x}, {hx}.2, {heq}⟩`"
  exact ⟨x, hx.2, heq⟩

Conclusion "
### 証明を振り返る
共通部分の元から出た値なら、その元を両方の像の証人に使えます。逆向きでは二つの証人が同じとは限らない点が障害です。
"
