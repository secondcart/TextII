import Game.Doc.CoreObjects
import Game.Topics.Maps

World "Maps"
Level 17
Title "恒等写像"

Introduction "
入力をそのまま返す写像を恒等写像といい、`id` と書きます。入力 x の型が数でも集合でも、`id x` の値を求めるのに計算の規則は要るでしょうか。
"

/-- 恒等写像。 -/
Statement {α : Type*} (x : α) : id x = x := by
  Hint "`id` の定義を開いたとき、入力 {x} に何か操作が加わりますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition id

Conclusion "
### 証明を振り返る
恒等写像はどの入力もそのまま返します。この一点ごとの等式が、合成の際に恒等写像を取り除ける理由です。
"
