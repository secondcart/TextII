import Game.Doc.CoreObjects
import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 14
Title "空の型の冪集合には元がある"

Introduction "
`Empty` は元を一つも持たない型です。そこから部分集合を一つ作るには、まず `Empty` の元を選ぶ必要があるでしょうか。

`Empty` と、その部分集合全体を表す型 `Set Empty` を区別しましょう。
"

/-- 空の型の冪集合には元がある。 -/
Statement : Nonempty (Set Empty) := by
  Hint "元が一つもない型でも、いつでも作れる部分集合を一つ挙げられますか。"
  Hint (hidden := true) "入力例　`exact ⟨(∅ : Set Empty)⟩`"
  exact ⟨(∅ : Set Empty)⟩

NewDefinition Empty

Conclusion "
### 証明を振り返る
何も含めないという決め方で `∅ : Set Empty` が得られます。これは `Set Empty` の元を一つ与えるので、`Nonempty (Set Empty)` が成り立ちます。
"
