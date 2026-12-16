import Game.Topics.Bijections

World "Bijections"
Level 18
Title "合成の等号から左逆写像の条件へ"

Introduction "
`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

第13ワールドの congrArg を利用して、合成写像の等号を値の等号に変えます。
"

/-- 合成の等号から左逆写像の条件へ。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hl : g ∘ f = id) : Function.LeftInverse g f := by
  Hint (strict := true) "任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "写像の等号の両辺を {x} に適用して点ごとの等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun k : {α} → {α} => k {x}) {hl}`"
  exact congrArg (fun k : α → α => k x) hl

Conclusion "
### 証明を振り返る
g ∘ f が恒等写像なら、任意の入力 x に両辺を作用させて g (f x) = x です。これが左逆の点ごとの条件です。
"
