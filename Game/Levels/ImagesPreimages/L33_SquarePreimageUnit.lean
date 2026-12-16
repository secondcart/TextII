import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 33
Title "演習15.5-B：区間 [-1,1] の逆像"

Introduction "平方の非負性から下側の条件は自動的に成立します。"

/-- 演習15.5-B：区間 [-1,1] の逆像。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "両辺の所属を不等式に展開します。"
  Hint (hidden := true) "入力例：`change (-1 ≤ x ^ 2 ∧ x ^ 2 ≤ 1) ↔ (-1 ≤ x ∧ x ≤ 1)`。変数名は画面に合わせてください。"
  change (-1 ≤ x ^ 2 ∧ x ^ 2 ≤ 1) ↔ (-1 ≤ x ∧ x ≤ 1)
  Hint (strict := true) "半径1について平方の上界の定理を使います。"
  Hint (hidden := true) "入力例：`have hb := TextII.sqLeBound x 1 (by norm_num)`。変数名は画面に合わせてください。"
  have hb := TextII.sqLeBound x 1 (by norm_num)
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num` で、定数の二乗だけを計算します。"
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [hone] at hb` で、変数の二乗には触れずに 1 の二乗だけを書き換えます。"
  rw [hone] at hb
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左辺の条件を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "平方の上界を区間への所属に変換します。"
  Hint (hidden := true) "入力例：`exact hb.mp h.2`。変数名は画面に合わせてください。"
  exact hb.mp h.2
  Hint "逆方向：区間への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "平方の下界と上界を示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "平方は非負なので -1 以上です。"
  Hint (hidden := true) "入力例：`linarith [sq_nonneg x]`。変数名は画面に合わせてください。"
  linarith [sq_nonneg x]
  Hint "区間の所属から平方の上界を得ます。"
  Hint (hidden := true) "入力例：`exact hb.mpr h`。変数名は画面に合わせてください。"
  exact hb.mpr h


Conclusion "逆像は [-1,1] です。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の入力 x を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 両辺の所属を不等式に展開します。 Lean：`change (-1 ≤ x ^ 2 ∧ x ^ 2 ≤ 1) ↔ (-1 ≤ x ∧ x ≤ 1)`\n4. 後で利用する中間結果を証明する。 半径1について平方の上界の定理を使います。 Lean：`have hb := TextII.sqLeBound x 1 (by norm_num)`\n5. 後で利用する中間結果を証明する。 Lean：`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num`\n6. 等式または同値を用いて書き換える。 Lean：`rw [hone] at hb`\n7. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n8. 仮定を置くか、任意の対象を固定する。 左辺の条件を仮定します。 Lean：`intro h`\n9. 得られた証明を現在の結論に適用する。 平方の上界を区間への所属に変換します。 Lean：`exact hb.mp h.2`\n10. 仮定を置くか、任意の対象を固定する。 逆方向：区間への所属を仮定します。 Lean：`intro h`\n11. 結論を構成する条件を個別に示す。 平方の下界と上界を示します。 Lean：`constructor`\n12. 線形の等式・不等式から結論を導く。 平方は非負なので -1 以上です。 Lean：`linarith [sq_nonneg x]`\n13. 得られた証明を現在の結論に適用する。 区間の所属から平方の上界を得ます。 Lean：`exact hb.mpr h`"
