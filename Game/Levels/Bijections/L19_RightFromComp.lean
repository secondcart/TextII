import Game.Topics.Bijections

World "Bijections"
Level 19
Title "合成の等号から右逆写像の条件へ"

Introduction "
`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

今度は終域上の合成写像を考えます。
"

/-- 合成の等号から右逆写像の条件へ。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  Hint (strict := true) "任意の出力 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "写像の等号の両辺を {y} に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun k : {β} → {β} => k {y}) {hr}`"
  exact congrArg (fun k : β → β => k y) hr

Conclusion "
### 証明を振り返る
f ∘ g が終域上の恒等写像なら、終域の任意の y に対して f (g y) = y です。この順序で g は f の右逆になります。
"
