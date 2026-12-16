import Game.Topics.OrderRelations

World "OrderRelations"
Level 31
Title "開区間の反転"

Introduction "
端点を含まない区間でも上限や下限は存在します。候補と端点の中点を取ると、より鋭い評価を探せます。

区間 (0,1) は x を 1-x に移しても区間内に残ります。
"

/-- 開区間の反転。 -/
Statement (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  Hint (strict := true) "区間の左側の不等式を取り出します。途中で使う `0 < {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx0 : 0 < {x} := {hx}.1`"
  have hx0 : 0 < x := hx.1
  Hint (strict := true) "区間の右側の不等式を取り出します。途中で使う `{x} < 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx1 : {x} < 1 := {hx}.2`"
  have hx1 : x < 1 := hx.2
  Hint (strict := true) "反転後の二つの不等式に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "1-{x} は正です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "1-{x} は 1 未満です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.openSup

Conclusion "
### 証明を振り返る
0 < x < 1 なら 0 < 1 − x < 1 です。中点を軸に区間を折り返すこの操作は、上端と下端の役割を入れ替えます。
"
