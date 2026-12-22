import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 5
Title "可算無限性の定義"

Introduction "
第2問では多くの番号が余りました。すべての自然数をちょうど一度ずつ使う対応があるとき、第18回の言葉で濃度をどう表せますか。
"

/-- 可算無限性の定義。 -/
Statement (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  Hint "可算無限の定義に現れる二つの型の順序を見ましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.CountablyInfinite
NewTheorem TextII.subsetCountable

Conclusion "
### 証明を振り返る
`TextII.CountablyInfinite α` は `TextII.SameSize ℕ α` と定義しました。両辺が定義によって一致するので `rfl` が使えます。有限型も許した第1問との違いは、全単射を求める点です。
"
