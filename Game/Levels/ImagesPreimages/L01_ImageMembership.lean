import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 1
Title "像の所属条件"

Introduction "第13回で学んだ Set.image を f に続く二つのシングルクォーテーションで表します。出力 y が像に属するとは、S 内の入力が y を与えることです。"

/-- 像の所属条件。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ f '' S ↔ ∃ x ∈ S, f x = y := by
  Hint "像の記法は Set.image f S です。定義上、両辺は同じ命題です。"
  rfl


Conclusion "像の所属は存在量化です。"
