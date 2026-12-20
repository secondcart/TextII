import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 2
Title "像への所属を証明する"

Introduction "
第1問の出力 y が最初から `f x` と書かれていて、`x ∈ S` も分かっています。像への所属を示すための入力を、どこから取ればよいでしょうか。
"

/-- 像への所属を証明する。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  Hint "既に所属が分かっている入力はどれですか。その入力を使って所属と出力の等式に分けましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{x}, ?_, ?_⟩`"
  refine ⟨x, ?_, ?_⟩
  Hint "{x} が {S} に属することは仮定 {hx} です。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx
  Hint "{f} {x} = {f} {x} を証明します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
f x が S の像に入ることを示すときは、もとの x 自身が証人です。x ∈ S が分かれば、出力の等式は両辺が一致します。
"
