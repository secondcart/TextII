import Game.Topics.Bijections

World "Bijections"
Level 13
Title "存在証明から証人を選ぶ"

Introduction "
Classical.choose h は存在証明 h から対象を選びます。選んだ対象の性質は Classical.choose_spec h で得ます。選択は一般に計算アルゴリズムを与えません。
"

/-- 存在証明から証人を選ぶ。 -/
Statement {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  Hint (strict := true) "Classical.choose_spec は、選んだ証人が元の条件を満たすという証明です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Classical.choose_spec {h}`"
  exact Classical.choose_spec h

NewTheorem Classical.choose_spec

Conclusion "
### 証明を振り返る
存在証明から選んだ元がもとの条件を満たすことは選択の仕様から従います。元を選ぶ操作と、その性質を使う操作を区別できます。
"
