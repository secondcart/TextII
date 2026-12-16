import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 23
Title "像と共通部分：常に成立する包含"

Introduction "
逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

共通部分から出発すると、一つの入力が両方の集合に属します。
"

/-- 像と共通部分：常に成立する包含。 -/
Statement {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  Hint (strict := true) "左辺の任意の元 y と所属の仮定を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "出力 {y} を与える共通部分の入力 x を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x, hx, heq⟩`"
  rcases hy with ⟨x, hx, heq⟩
  Hint (strict := true) "{S} の像と {T} の像への所属を別々に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{x} は {S} に属するので同じ証人が使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{x}, {hx}.1, {heq}⟩`"
  exact ⟨x, hx.1, heq⟩
  Hint (strict := true) "{x} は {T} にも属するので同じ証人が使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{x}, {hx}.2, {heq}⟩`"
  exact ⟨x, hx.2, heq⟩

Conclusion "
### 証明を振り返る
共通部分の元から出た値なら、その元を両方の像の証人に使えます。逆向きでは二つの証人が同じとは限らない点が障害です。
"
