import Game.Topics.Maps

World "Maps"
Level 33
Title "足してから二倍する"

Introduction "
第32問とは順序を入れ替え、先に 1 を足します。二倍する操作は、先に加えた 1 にも作用するでしょうか。合成を開いた式と右辺の式を見比べましょう。
"

/-- 足してから二倍する。 -/
Statement : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  Hint "任意の入力を取ります。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "先に加算を済ませた値が二倍されるよう、括弧の位置に注意して合成を書き直します。"
  Hint (hidden := true) "入力例　`change 2 * ({x} + 1) = 2 * {x} + 2`"
  change 2 * (x + 1) = 2 * x + 2
  Hint "分配法則による等式を示します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.addAfterDouble

Conclusion "
### 紙の証明
先に 1 を加え、次にその全体を 2 倍すると 2(x+1) = 2x+2 です。どの実数 x でも成立するので、関数としての等号を得ます。
"
