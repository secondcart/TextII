import Game.Topics.Bijections

World "Bijections"
Level 19
Title "合成の等号から右逆写像の条件へ"

Introduction "
第18問では定義域の元に注目しました。`f ∘ g = id` から第17問の条件を得るには、どちらの型の元に両辺を適用すればよいでしょうか。
"

/-- 合成の等号から右逆写像の条件へ。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  Hint "任意の出力 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint "写像の等式 {hr} の両辺を {y} に適用すると、右逆の条件が得られます。"
  Hint (hidden := true) "入力例　`exact congrFun {hr} {y}`"
  exact congrFun hr y

Conclusion "
### 証明を振り返る
f ∘ g が終域上の恒等写像なら、終域の任意の y に対して f (g y) = y です。この順序で g は f の右逆になります。
"
