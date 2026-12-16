import Game.Topics.Maps

World "Maps"
Level 33
Title "足してから二倍する"

Introduction "
倍にする操作と 1 を足す操作を比べます。結合する順序と、関数を適用する順序は区別しましょう。

今度は g、次に f を作用させます。
"

/-- 足してから二倍する。 -/
Statement : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  Hint (strict := true) "任意の入力を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`funext x`"
  funext x
  Hint (strict := true) "合成と写像の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * ({x} + 1) = 2 * {x} + 2`"
  change 2 * (x + 1) = 2 * x + 2
  Hint (strict := true) "分配法則による等式を示します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem TextII.addAfterDouble

Conclusion "
### 紙の証明
先に 1 を加え、次にその全体を 2 倍すると 2(x+1) = 2x+2 です。どの実数 x でも成立するので、関数としての等号を得ます。
"
