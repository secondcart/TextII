import Game.Doc.Support
import Game.Topics.Maps

World "Maps"
Level 29
Title "制限した写像の像"

Introduction "
定義域を非負実数に制限しても終域は実数です。内側の山括弧は部分型、外側は存在命題の証明を作ります。
"

/-- 制限した写像の像。 -/
Statement : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の出力 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "値域を原像の存在に、半直線を不等式に直して比べましょう。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_range, Set.mem_Ici, TextII.shiftedRestricted, TextII.shiftedSquare]`"
  simp only [Set.mem_range, Set.mem_Ici, TextII.shiftedRestricted, TextII.shiftedSquare]
  Hint (strict := true) "像に入るための必要条件と十分条件を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "像に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "部分型の入力 x を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x, hx⟩`"
  rcases hy with ⟨x, hx⟩
  Hint (strict := true) "平方の非負性を用意します。途中で使う `0 ≤ ↑{x} ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 0 ≤ {x}.val ^ 2 := sq_nonneg {x}.val`"
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  Hint (strict := true) "等式と非負性を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "逆方向の仮定を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "途中で使う `0 ≤ {y} + 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hnonneg : 0 ≤ {y} + 1 := by linarith`"
  have hnonneg : 0 ≤ y + 1 := by linarith
  Hint (strict := true) "非負性を持つ部分型の値を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨⟨Real.sqrt ({y} + 1), Real.sqrt_nonneg _⟩, ?_⟩`"
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  Hint (strict := true) "平方根の二乗を書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Real.sq_sqrt {hnonneg}]`"
  rw [Real.sq_sqrt hnonneg]
  Hint (strict := true) "残りの等式を示します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem Real.sqrt_nonneg TextII.shiftedRange Set.mem_Ici Set.mem_range Set.mem_image
NewDefinition TextII.shiftedRestricted

Conclusion "
### 紙の証明
非負の x に対しても x²−1 ≥ −1 です。任意の y ≥ −1 に対し √(y+1) は非負なので、制限した定義域に入ります。この入力の出力は y であり、像は変わりません。
"
