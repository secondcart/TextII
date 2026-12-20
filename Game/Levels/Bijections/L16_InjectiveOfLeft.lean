import Game.Topics.Bijections

World "Bijections"
Level 16
Title "左逆写像があれば単射"

Introduction "
今度は逆に、`∀ x, g (f x) = x` を仮定します。これが `Function.LeftInverse g f`、つまり g が f の左逆写像であるという条件です。二つの出力が等しいとき、両辺に g を作用させて何を取り戻せますか。
"

/-- 左逆写像があれば単射。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  Hint "任意の入力 a, b と出力の等号を仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "出力の等式 {hab} の両辺にどの写像を作用させれば、左逆の仮定 {hl} を使える形になりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {g} ({f} {a}) = {g} ({f} {b}) := congrArg {g} {hab}`"
  have heq : g (f a) = g (f b) := congrArg g hab
  Hint "左逆写像の条件で両辺を元の入力に戻します。"
  Hint (hidden := true) "入力例　`rw [{hl} {a}, {hl} {b}] at {heq}`"
  rw [hl a, hl b] at heq
  Hint "得られた {a} = {b} が目標です。"
  Hint (hidden := true) "入力例　`exact {heq}`"
  exact heq

NewDefinition Function.LeftInverse
NewTheorem TextII.inverseLeft

Conclusion "
### 証明を振り返る
同じ出力に左逆写像を作用させれば、元の入力がそれぞれ復元されます。出力が等しいとき入力も等しいので単射です。
"
