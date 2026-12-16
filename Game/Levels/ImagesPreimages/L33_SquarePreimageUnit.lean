import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 33
Title "区間 [-1,1] の逆像"

Introduction "
T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

平方の非負性から下側の条件は自動的に成立します。
"

/-- 区間 [-1,1] の逆像。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "両辺の所属を不等式に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_preimage, Set.mem_Icc, TextII.squareMap]`"
  simp only [Set.mem_preimage, Set.mem_Icc, TextII.squareMap]
  Hint (strict := true) "半径1について平方の上界の定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hb := TextII.sqLeBound {x} 1 (by norm_num)`"
  have hb := TextII.sqLeBound x 1 (by norm_num)
  Hint (strict := true) "途中で使う `1 ^ 2 = 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num`"
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  Hint (strict := true) "等式または同値の一方を他方に置き換えて、既知の形に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hone}] at {hb}`"
  rw [hone] at hb
  Hint (strict := true) "同値を二方向に分けます。最初は `-1 ≤ {x} ^ 2 ∧ {x} ^ 2 ≤ 1 → -1 ≤ {x} ∧ {x} ≤ 1` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左辺の条件を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "平方の上界を区間への所属に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hb}.mp {h}.2`"
  exact hb.mp h.2
  Hint (strict := true) "逆方向：区間への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "平方の下界と上界を示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "平方は非負なので -1 以上です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [sq_nonneg {x}]`"
  linarith [sq_nonneg x]
  Hint (strict := true) "区間の所属から平方の上界を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hb}.mpr {h}`"
  exact hb.mpr h

Conclusion "
### 紙の証明
平方は非負なので下側の制約 −1 ≤ x² は自動的です。残る x² ≤ 1 は −1 ≤ x ≤ 1 と同値です。よって逆像は閉区間 [−1,1] そのものです。
"
