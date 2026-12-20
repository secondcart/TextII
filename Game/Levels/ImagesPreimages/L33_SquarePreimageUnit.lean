import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 33
Title "区間 [-1,1] の逆像"

Introduction "
平方写像で [−1, 1] から出発し、まず逆像を求めます。二つの端点の条件のうち、平方の非負性だけで満たされるのはどちらでしょうか。
"

/-- 区間 [-1,1] の逆像。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  Hint "集合の外延性で、任意の入力 x について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "両辺の所属を不等式に展開します。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_preimage, Set.mem_Icc, TextII.squareMap]`"
  simp only [Set.mem_preimage, Set.mem_Icc, TextII.squareMap]
  Hint (strict := true) "半径1について平方の上界の定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hb := TextII.sqLeBound {x} 1 (by norm_num)`"
  have hb := TextII.sqLeBound x 1 (by norm_num)
  Hint (strict := true) "変数の平方を残したまま、半径の二乗だけを簡単にする等式を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num`"
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  Hint "半径の二乗を計算した等式を、上界についての同値に使いましょう。"
  Hint (hidden := true) "入力例　`rw [{hone}] at {hb}`"
  rw [hone] at hb
  Hint "同値を二方向に分けます。最初は `-1 ≤ {x} ^ 2 ∧ {x} ^ 2 ≤ 1 → -1 ≤ {x} ∧ {x} ≤ 1` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左辺の条件を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "平方の上界を区間への所属に変換します。"
  Hint (hidden := true) "入力例　`exact {hb}.mp {h}.2`"
  exact hb.mp h.2
  Hint "逆方向：区間への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "平方の下界と上界を示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "平方は非負なので -1 以上です。"
  Hint (hidden := true) "入力例　`linarith [sq_nonneg {x}]`"
  linarith [sq_nonneg x]
  Hint "区間の所属から平方の上界を得ます。"
  Hint (hidden := true) "入力例　`exact {hb}.mpr {h}`"
  exact hb.mpr h

Conclusion "
### 紙の証明
平方は非負なので下側の条件 −1 ≤ x² は自動的に成り立ちます。残る x² ≤ 1 は −1 ≤ x ≤ 1 と同値です。よって逆像は閉区間 [−1, 1] です。第9問で平方の上界から入力の範囲を求める向きに排中律を使っています。
"
