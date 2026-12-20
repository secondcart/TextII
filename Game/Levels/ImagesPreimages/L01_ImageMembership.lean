import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 1
Title "像の所属条件"

Introduction "
第13回では入力の範囲を制限しました。今度は、出力 y がその範囲から得られるかを考えます。`Set.image f S` は `f '' S` と書きます。二つの引用符の右に置く S は、定義域と終域のどちらの部分集合でしょうか。
"

/-- 像の所属条件。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ f '' S ↔ ∃ x ∈ S, f x = y := by
  Hint "`{f} '' {S}` の定義を思い出しましょう。右辺には、どんな入力と条件が並んでいますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
像の元 y には、それを生む入力 x が必要です。S への所属と f x = y という等式の両方を満たす x が証人になります。
"
