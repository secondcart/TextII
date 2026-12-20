import Game.Topics.Bijections

World "Bijections"
Level 18
Title "合成の等号から左逆写像の条件へ"

Introduction "
第11問のような写像の等式 `g ∘ f = id` から、第16問の点ごとの条件を取り出せますか。第13回第16問の `congrFun` で両辺を同じ入力に適用します。
"

/-- 合成の等号から左逆写像の条件へ。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hl : g ∘ f = id) : Function.LeftInverse g f := by
  Hint "任意の入力 x を取ります。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "`congrFun` に写像の等式 {hl} と入力 {x} を渡しましょう。"
  Hint (hidden := true) "入力例　`exact congrFun {hl} {x}`"
  exact congrFun hl x

Conclusion "
### 証明を振り返る
g ∘ f が恒等写像なら、任意の入力 x に両辺を作用させて g (f x) = x です。これが左逆の点ごとの条件です。
"
