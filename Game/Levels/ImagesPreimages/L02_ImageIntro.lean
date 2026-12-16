import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 2
Title "像への所属を証明する"

Introduction "
像への所属は「元の集合に原像がある」という存在命題です。逆像への所属なら、与えられた入力で関数を評価します。

入力 x が S に属するなら、出力 f x は S の像に属します。
"

/-- 像への所属を証明する。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  Hint (strict := true) "証人を {x} に選び、所属と等号の二つのゴールを作ります。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{x}, ?_, ?_⟩`"
  refine ⟨x, ?_, ?_⟩
  Hint (strict := true) "{x} が {S} に属することは仮定 {hx} です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "{f} {x} = {f} {x} を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
f x が S の像に入ることを示すときは、もとの x 自身が証人です。x ∈ S が分かれば、出力の等式は両辺が一致します。
"
