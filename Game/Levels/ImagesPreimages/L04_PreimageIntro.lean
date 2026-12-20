import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 4
Title "逆像への所属を証明する"

Introduction "
第2問では像に入ることを示すために入力を与えました。逆像への所属を示すときも、別の入力を探す必要があるでしょうか。
"

/-- 逆像への所属を証明する。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) (x : α) (hx : f x ∈ T) : x ∈ f ⁻¹' T := by
  Hint "仮定 {hx} がそのまま使えます。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 証明を振り返る
f x ∈ T はそのまま x が T の逆像に属する条件です。この判定には f の単射性も全射性も使いません。
"
