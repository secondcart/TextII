import Game.Topics.Bijections

World "Bijections"
Level 16
Title "左逆写像があれば単射"

Introduction "
左逆写像の条件は任意の x について g (f x) = x です。このゲームの calc を一手ずつの書き換えに直しています。
"

/-- 左逆写像があれば単射。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  Hint (strict := true) "任意の入力 a, b と出力の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "等号の両辺に {g} を適用します。途中で使う `{g} ({f} {a}) = {g} ({f} {b})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {g} ({f} {a}) = {g} ({f} {b}) := congrArg {g} {hab}`"
  have heq : g (f a) = g (f b) := congrArg g hab
  Hint (strict := true) "左逆写像の条件で両辺を元の入力に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hl} {a}, {hl} {b}] at {heq}`"
  rw [hl a, hl b] at heq
  Hint (strict := true) "得られた {a} = {b} が目標です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {heq}`"
  exact heq

NewDefinition Function.LeftInverse
NewTheorem TextII.inverseLeft

Conclusion "
### 証明を振り返る
同じ出力に左逆写像を作用させれば、元の入力がそれぞれ復元されます。出力が等しいとき入力も等しいので単射です。
"
