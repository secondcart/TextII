import Game.Topics.Maps

World "Maps"
Level 18
Title "部分型による写像の制限"

Introduction "制限は定義域を S の元からなる部分型に変更し、終域を維持します。x.val は元の型の値、x.property は所属証明です。"

/-- 部分型による写像の制限。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (x : {x : α // x ∈ S}) : TextII.restrictTo f S x = f x.val := by
  Hint "制限は元の写像に部分型の値を渡します。"
  rfl

NewDefinition TextII.restrictTo

Conclusion "制限後も残った入力への対応は同じです。"
