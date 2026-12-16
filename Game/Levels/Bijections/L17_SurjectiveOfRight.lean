import Game.Topics.Bijections

World "Bijections"
Level 17
Title "右逆写像があれば全射"

Introduction "
`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

右逆写像の条件は任意の y について f (g y) = y です。
"

/-- 右逆写像があれば全射。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  Hint (strict := true) "終域の任意の元 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "右逆写像による値 {g} {y} を入力の証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{g} {y}, ?_⟩`"
  refine ⟨g y, ?_⟩
  Hint (strict := true) "右逆写像の条件 {f} ({g} {y}) = {y} を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hr} {y}`"
  exact hr y

NewDefinition Function.RightInverse

Conclusion "
### 証明を振り返る
右逆写像 g は任意の y に原像 g y を指定します。f (g y) = y をそのまま使えば全射性が従います。
"
