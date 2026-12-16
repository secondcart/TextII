import Game.Topics.Bijections

World "Bijections"
Level 12
Title "一次写像の逆：右から合成"

Introduction "
`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

もう一方の合成 f ∘ g = id も確認します。
"

/-- 一次写像の逆：右から合成。 -/
Statement : TextII.affine ∘ TextII.affineInv = id := by
  Hint (strict := true) "任意の出力 y について値の等号を示します。"
  Hint (hidden := true) (strict := true) "入力例　`funext y`"
  funext y
  Hint (strict := true) "affineInv の後に affine を作用させます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * (({y} - 1) / 2) + 1 = {y}`"
  change 2 * ((y - 1) / 2) + 1 = y
  Hint (strict := true) "計算によって元の {y} に戻ることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
y から 1 を引いて 2 で割った値を一次写像に入れると、出力は y です。今回は終域の任意の点が戻ることを確かめました。
"
