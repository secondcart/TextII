import Game.Topics.Bijections

World "Bijections"
Level 3
Title "全射の定義を読む"

Introduction "
単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

全射性は終域のすべての元に対して入力が存在する性質です。入力は出力 y に応じて選べます。
"

/-- 全射の定義を読む。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ y : β, ∃ x : α, f x = y) : Function.Surjective f := by
  Hint (strict := true) "終域の任意の元 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "{y} に対応する入力の存在証明を仮定 {h} から取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {y}`"
  exact h y

NewDefinition Function.Surjective

Conclusion "
### 証明を振り返る
全射性ではまず終域の y が任意に指定されます。それから f x = y を満たす x を探すため、入力は y に応じて選べます。
"
