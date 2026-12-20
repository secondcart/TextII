import Game.Topics.Maps

World "Maps"
Level 18
Title "部分型による写像の制限"

Introduction "
第14問では終域を替えました。今度は定義域を S に制限します。新しい入力 x は、元の型の値 `x.val` と、S への所属の証明 `x.property` を持ちます。元の f へ渡すのはどちらでしょうか。
"

/-- 部分型による写像の制限。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (x : {x : α // x ∈ S}) : TextII.restrictTo f S x = f x.val := by
  Hint "`{x}.val` はどの型の値でしょうか。制限した写像が {f} に渡すものと比べましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.restrictTo

Conclusion "
### 証明を振り返る
定義域を S に制限すると、入力には S への所属の証明が付きます。計算にはその元の値だけを使うので、制限前と同じ出力です。
"
