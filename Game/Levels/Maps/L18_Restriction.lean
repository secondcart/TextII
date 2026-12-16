import Game.Topics.Maps

World "Maps"
Level 18
Title "部分型による写像の制限"

Introduction "
制限は定義域を S の元からなる部分型に変更し、終域を維持します。x.val は元の型の値、x.property は所属証明です。
"

/-- 部分型による写像の制限。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (x : {x : α // x ∈ S}) : TextII.restrictTo f S x = f x.val := by
  Hint (strict := true) "制限は元の写像に部分型の値を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.restrictTo

Conclusion "
### 証明を振り返る
定義域を S に制限すると、入力には S への所属の証明が付きます。計算にはその元の値だけを使うので、制限前と同じ出力です。
"
