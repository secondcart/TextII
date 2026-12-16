import Game.Topics.Maps

World "Maps"
Level 28
Title "元の写像の像"

Introduction "
f(x)=x²−1 の像を求めます。平方の非負性と、y+1 の平方根を証人に選ぶことが核心です。
"

/-- 元の写像の像。 -/
Statement : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "所属条件を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (∃ x : ℝ, x ^ 2 - 1 = {y}) ↔ -1 ≤ {y}`"
  change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y
  Hint (strict := true) "同値を二方向に分けます。最初は `(∃ x, x ^ 2 - 1 = {y}) → -1 ≤ {y}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "像に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "入力を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x, hx⟩`"
  rcases hy with ⟨x, hx⟩
  Hint (strict := true) "平方の非負性を用意します。途中で使う `0 ≤ {x} ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 0 ≤ {x} ^ 2 := sq_nonneg {x}`"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint (strict := true) "等式と非負性から {y} ≥ -1 を示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "逆方向では {y} ≥ -1 を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "途中で使う `0 ≤ {y} + 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hnonneg : 0 ≤ {y} + 1 := by linarith`"
  have hnonneg : 0 ≤ y + 1 := by linarith
  Hint (strict := true) "平方根を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Real.sqrt ({y} + 1), ?_⟩`"
  refine ⟨Real.sqrt (y + 1), ?_⟩
  Hint (strict := true) "平方根の二乗を {y}+1 に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Real.sq_sqrt {hnonneg}]`"
  rw [Real.sq_sqrt hnonneg]
  Hint (strict := true) "残りの等式を示します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem TextII.mapCompId
NewDefinition TextII.shiftedSquare

Conclusion "
### 紙の証明
x² は非負なので x²−1 は −1 以上です。逆に y ≥ −1 なら y+1 の平方根を入力に選べます。その平方は y+1 なので求める出力 y が得られます。
"
