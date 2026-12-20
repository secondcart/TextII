import Game.Topics.Maps

World "Maps"
Level 12
Title "像への所属を存在量化で読む"

Introduction "
`f : α → β` の終域は β 全体です。その中で実際に出力される値の集合を像（値域）といい、`Set.range f` と書きます。ある値 y が像に入ることを、入力についての存在命題でどう表せますか。
"

/-- 像への所属を存在量化で読む。 -/
Statement {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  Hint "出力 {y} に届く入力の存在を表すのが `Set.range` です。左右を定義に戻して比べましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition Set.range

Conclusion "
### 証明を振り返る
y が像に入るとは、`f x = y` を満たす入力 x が少なくとも一つ存在することです。第4問では入力を固定しました。今回は出力を固定して入力を探すので、一意性は求めません。
"
