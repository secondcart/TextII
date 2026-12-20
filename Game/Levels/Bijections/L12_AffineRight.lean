import Game.Topics.Bijections

World "Bijections"
Level 12
Title "一次写像の逆：右から合成"

Introduction "
第11問と合成の順を入れ替えます。今度は終域の値 y から出発し、入力を求めてから一次写像を作用させます。どの y に対しても元に戻るでしょうか。
"

/-- 一次写像の逆：右から合成。 -/
Statement : TextII.affine ∘ TextII.affineInv = id := by
  Hint "任意の出力 y について値の等号を示します。"
  Hint (hidden := true) "入力例　`funext y`"
  funext y
  Hint "`affineInv` の後に `affine` を作用させます。"
  Hint (hidden := true) "入力例　`change 2 * (({y} - 1) / 2) + 1 = {y}`"
  change 2 * ((y - 1) / 2) + 1 = y
  Hint "計算によって元の {y} に戻ることを示します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
y から 1 を引いて 2 で割った値を一次写像に入れると、出力は y です。今回は終域の任意の点が戻ることを確かめました。
"
