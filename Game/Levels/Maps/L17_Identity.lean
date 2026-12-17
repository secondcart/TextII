import Game.Doc.CoreObjects
import Game.Topics.Maps

World "Maps"
Level 17
Title "恒等写像"

Introduction "
部分型の元 x は、値 `x.val` と条件の証明 `x.property` を持ちます。写像に渡す値と所属を示す証拠を区別しましょう。

恒等写像 `id` は入力と出力が同じ写像です。
"

/-- 恒等写像。 -/
Statement {α : Type*} (x : α) : id x = x := by
  Hint "恒等写像は入力をそのまま返します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition id

Conclusion "
### 証明を振り返る
恒等写像はどの入力もそのまま返します。この一点ごとの等式が、合成の際に恒等写像を取り除ける理由です。
"
