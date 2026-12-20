import Game.Topics.Bijections

World "Bijections"
Level 13
Title "存在証明から証人を選ぶ"

Introduction "
第4問では方程式を解いて入力を式で書けました。存在証明 `h : ∃ x, P x` だけが手元にあるときはどうでしょうか。ここでは**選択公理**を使います。`Classical.choose h` は条件を満たす元を一つ指し、候補が複数あるときにどれを選ぶかは一般には分かりません。`Classical.choose_spec h` は、その元が条件を満たす証明です。
"

/-- 存在証明から証人を選ぶ。 -/
Statement {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  Hint "元そのものと、その元が条件を満たす証明のうち、ゴールが求めているのはどちらですか。"
  Hint (hidden := true) "入力例　`exact Classical.choose_spec {h}`"
  exact Classical.choose_spec h

NewDefinition Classical.choose
NewTheorem Classical.choose_spec

Conclusion "
### 証明を振り返る
`Classical.choose h` が与えるのは元であり、`Classical.choose_spec h` が与えるのはその元についての証明です。選択公理を使えば存在から元を一つ選べますが、一般にその元を計算する手順が得られるわけではありません。
"
