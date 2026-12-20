import Game.Doc.Support
import Game.Topics.Maps

World "Maps"
Level 29
Title "制限した写像の像"

Introduction "
第28問の写像の定義域を非負の実数に限ります。負の入力を除いても同じ像が得られるでしょうか。今回は出力を作る入力と、その入力が非負である証明を一緒に用意します。
"

/-- 制限した写像の像。 -/
Statement : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  Hint "定義域が変わっても出力は実数です。外延性を使って実数ごとに所属を比べます。"
  Hint (hidden := true) "入力例　`ext y`"
  ext y
  Hint "値域を原像の存在に、半直線を不等式に直して比べましょう。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_range, Set.mem_Ici, TextII.shiftedRestricted, TextII.shiftedSquare]`"
  simp only [Set.mem_range, Set.mem_Ici, TextII.shiftedRestricted, TextII.shiftedSquare]
  Hint "像に入るための必要条件と十分条件を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "像に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint "部分型の入力 x を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨x, hx⟩`"
  rcases hy with ⟨x, hx⟩
  Hint (strict := true) "部分型の入力 {x} から実数の値を取り出します。その二乗が負にならないことを示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 0 ≤ {x}.val ^ 2 := sq_nonneg {x}.val`"
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  Hint "等式と非負性を組み合わせます。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "逆方向の仮定を取ります。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "出力の下限から、1 を引く前の値の符号を確かめましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hnonneg : 0 ≤ {y} + 1 := by linarith`"
  have hnonneg : 0 ≤ y + 1 := by linarith
  Hint "出力 {y} を与える候補のうち、非負と証明できるものはどれですか。候補と非負性を組にします。"
  Hint (hidden := true) "入力例　`refine ⟨⟨Real.sqrt ({y} + 1), Real.sqrt_nonneg _⟩, ?_⟩`"
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  Hint "部分型から値を取り出した後は、第28問と同じ定理で二乗を書き換えられます。"
  Hint (hidden := true) "入力例　`rw [Real.sq_sqrt {hnonneg}]`"
  rw [Real.sq_sqrt hnonneg]
  Hint "残りの等式を示します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem Real.sqrt_nonneg TextII.shiftedRange Set.mem_Ici Set.mem_range Set.mem_image
NewDefinition TextII.shiftedRestricted

Conclusion "
### 紙の証明
非負の x に対しても x²−1 ≥ −1 です。任意の y ≥ −1 に対し √(y+1) は非負なので、制限した定義域に入ります。この入力の出力は y であり、像は変わりません。
"
