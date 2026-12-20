import Game.Topics.Bijections

World "Bijections"
Level 3
Title "全射の定義を読む"

Introduction "
今度は終域の側から考えます。どの y に対しても `f x = y` となる入力 x が少なくとも一つあれば、f は**全射**です。`Function.Surjective f` を示すとき、最初に受け取るのは x と y のどちらでしょうか。
"

/-- 全射の定義を読む。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ y : β, ∃ x : α, f x = y) : Function.Surjective f := by
  Hint "終域の任意の元 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint "{y} に対応する入力の存在証明を仮定 {h} から取り出します。"
  Hint (hidden := true) "入力例　`exact {h} {y}`"
  exact h y

NewDefinition Function.Surjective

Conclusion "
### 証明を振り返る
全射性ではまず終域の y が任意に指定されます。それから f x = y を満たす x を探すため、入力は y に応じて選べます。
"
