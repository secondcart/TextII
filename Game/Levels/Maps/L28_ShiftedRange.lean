import Game.Topics.Maps

World "Maps"
Level 28
Title "元の写像の像"

Introduction "
第13問の平方写像の出力から一律に 1 を引いた写像が `TextII.shiftedSquare` です。像の下端はどこに移るでしょうか。その下端を含め、それより上の値がすべて得られることも示しましょう。
"

/-- 元の写像の像。 -/
Statement : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  Hint "任意の出力について、像に入る条件と区間に入る条件を比較します。"
  Hint (hidden := true) "入力例　`ext y`"
  ext y
  Hint "左の条件はある入力に対する等式、右の条件は {y} の下限を示す不等式です。"
  Hint (hidden := true) "入力例　`change (∃ x : ℝ, x ^ 2 - 1 = {y}) ↔ -1 ≤ {y}`"
  change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y
  Hint "同値を二方向に分けます。最初は `(∃ x, x ^ 2 - 1 = {y}) → -1 ≤ {y}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "像に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint "入力を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨x, hx⟩`"
  rcases hy with ⟨x, hx⟩
  Hint (strict := true) "1 を引く前の値に注目します。入力 {x} がどんな実数でも、その二乗の下限はいくつですか。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 0 ≤ {x} ^ 2 := sq_nonneg {x}`"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "等式と非負性から {y} ≥ -1 を示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "逆方向では {y} ≥ -1 を仮定します。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "出力 {y} に 1 を足し戻すと、二乗で作りたい値になります。その値が非負だと分かりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hnonneg : 0 ≤ {y} + 1 := by linarith`"
  have hnonneg : 0 ≤ y + 1 := by linarith
  Hint "二乗してから 1 を引くと {y} になる入力を、どう選べばよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨Real.sqrt ({y} + 1), ?_⟩`"
  refine ⟨Real.sqrt (y + 1), ?_⟩
  Hint "いま示した非負性を使い、選んだ入力の二乗を簡単にしましょう。"
  Hint (hidden := true) "入力例　`rw [Real.sq_sqrt {hnonneg}]`"
  rw [Real.sq_sqrt hnonneg]
  Hint "残りの等式を示します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.mapCompId
NewDefinition TextII.shiftedSquare

Conclusion "
### 紙の証明
x² は非負なので x²−1 は −1 以上です。逆に y ≥ −1 なら y+1 の平方根を入力に選べます。その平方は y+1 なので求める出力 y が得られます。
"
