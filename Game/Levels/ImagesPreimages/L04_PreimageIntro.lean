import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 4
Title "逆像への所属を証明する"

Introduction "
像への所属は「元の集合に原像がある」という存在命題です。逆像への所属なら、与えられた入力で関数を評価します。

像の場合と違い、存在命題の証人を選ぶ必要はありません。
"

/-- 逆像への所属を証明する。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) (x : α) (hx : f x ∈ T) : x ∈ f ⁻¹' T := by
  Hint (strict := true) "仮定 {hx} がそのまま使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 証明を振り返る
f x ∈ T はそのまま x が T の逆像に属する条件です。この判定には f の単射性も全射性も使いません。
"
