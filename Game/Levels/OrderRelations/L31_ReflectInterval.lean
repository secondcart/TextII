import Game.Topics.OrderRelations

World "OrderRelations"
Level 31
Title "開区間の反転"

Introduction "
数直線上で x を `1 - x` に移すと、0 と 1 の位置が入れ替わります。区間の内側の点はどこへ移るでしょうか。次の問題で、上端についての結果を下端に応用します。
"

/-- 開区間の反転。 -/
Statement (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  Hint (strict := true) "反転した点が 1 より小さいことには、元の点 {x} が左端より大きいことが使えます。"
  Hint (hidden := true) (strict := true) "入力例　`have hx0 : 0 < {x} := {hx}.1`"
  have hx0 : 0 < x := hx.1
  Hint (strict := true) "反転した点が正であることには、元の点 {x} が右端より小さいことが使えます。"
  Hint (hidden := true) (strict := true) "入力例　`have hx1 : {x} < 1 := {hx}.2`"
  have hx1 : x < 1 := hx.2
  Hint "反転後の二つの不等式に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "1-{x} は正です。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "1-{x} は 1 未満です。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.openSup

Conclusion "
### 証明を振り返る
0 < x < 1 なら 0 < 1 − x < 1 です。中点を軸に区間を折り返すこの操作は、上端と下端の役割を入れ替えます。
"
