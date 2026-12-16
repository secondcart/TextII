import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 17
Title "一点集合の逆像は二点になる"

Introduction "平方写像は全単射ではありませんが、一点集合の逆像は求められます。"

/-- 一点集合の逆像は二点になる。 -/
Statement : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "逆像と一点集合の所属を展開します。"
  Hint (hidden := true) "入力例：`change x ^ 2 = 4 ↔ x ∈ (\\{-2, 2} : Set ℝ)`。変数名は画面に合わせてください。"
  change x ^ 2 = 4 ↔ x ∈ ({-2, 2} : Set ℝ)
  Hint "二点集合の所属を二つの等号の選言に変換します。"
  Hint (hidden := true) "入力例：`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`。変数名は画面に合わせてください。"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "平方が4であると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "平方の上界を得ます。"
  Hint (hidden := true) "入力例：`have h1 : x ^ 2 ≤ 4 := by nlinarith only [h]`。変数名は画面に合わせてください。"
  have h1 : x ^ 2 ≤ 4 := by nlinarith only [h]
  Hint (strict := true) "x の上下の境界を得ます。"
  Hint (hidden := true) "入力例：`have hb := (TextII.sqLeTwo x).mp h1`。変数名は画面に合わせてください。"
  have hb := (TextII.sqLeTwo x).mp h1
  Hint (strict := true) "平方の下界を得ます。"
  Hint (hidden := true) "入力例：`have h2 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [h]`。変数名は画面に合わせてください。"
  have h2 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [h]
  Hint (strict := true) "x が負側または正側の範囲に入ることを得ます。"
  Hint (hidden := true) "入力例：`have hc := (TextII.boundLeSq x 2 (by norm_num)).mp h2`。変数名は画面に合わせてください。"
  have hc := (TextII.boundLeSq x 2 (by norm_num)).mp h2
  Hint "負側と正側に分けます。"
  Hint (hidden := true) "入力例：`rcases hc with hn | hp`。変数名は画面に合わせてください。"
  rcases hc with hn | hp
  Hint "負側では x = -2 を示します。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "二つの境界から等号が従います。"
  Hint (hidden := true) "入力例：`linarith only [hb.1, hn]`。変数名は画面に合わせてください。"
  linarith only [hb.1, hn]
  Hint "正側では x = 2 を示します。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "二つの境界から等号が従います。"
  Hint (hidden := true) "入力例：`linarith only [hb.2, hp]`。変数名は画面に合わせてください。"
  linarith only [hb.2, hp]
  Hint "逆方向：x が -2 または 2 に等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "二つの場合に分けます。"
  Hint (hidden := true) "入力例：`rcases h with hn | hp`。変数名は画面に合わせてください。"
  rcases h with hn | hp
  Hint "x を -2 に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "負の数の平方を計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num
  Hint "x を 2 に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "正の数の平方を計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num


Conclusion "一点集合の逆像には複数の元が含まれることがあります。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の入力 x を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 逆像と一点集合の所属を展開します。 Lean：`change x ^ 2 = 4 ↔ x ∈ ({-2, 2} : Set ℝ)`\n4. 等式または同値を用いて書き換える。 二点集合の所属を二つの等号の選言に変換します。 Lean：`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`\n5. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 平方が4であると仮定します。 Lean：`intro h`\n7. 後で利用する中間結果を証明する。 平方の上界を得ます。 Lean：`have h1 : x ^ 2 ≤ 4 := by nlinarith only [h]`\n8. 後で利用する中間結果を証明する。 x の上下の境界を得ます。 Lean：`have hb := (TextII.sqLeTwo x).mp h1`\n9. 後で利用する中間結果を証明する。 平方の下界を得ます。 Lean：`have h2 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [h]`\n10. 後で利用する中間結果を証明する。 x が負側または正側の範囲に入ることを得ます。 Lean：`have hc := (TextII.boundLeSq x 2 (by norm_num)).mp h2`\n11. 仮定を分解し、必要な証人や条件を取り出す。 負側と正側に分けます。 Lean：`rcases hc with hn | hp`\n12. 選言の左側を示す。 負側では x = -2 を示します。 Lean：`left`\n13. 線形の等式・不等式から結論を導く。 二つの境界から等号が従います。 Lean：`linarith only [hb.1, hn]`\n14. 選言の右側を示す。 正側では x = 2 を示します。 Lean：`right`\n15. 線形の等式・不等式から結論を導く。 二つの境界から等号が従います。 Lean：`linarith only [hb.2, hp]`\n16. 仮定を置くか、任意の対象を固定する。 逆方向：x が -2 または 2 に等しいと仮定します。 Lean：`intro h`\n17. 仮定を分解し、必要な証人や条件を取り出す。 二つの場合に分けます。 Lean：`rcases h with hn | hp`\n18. 等しい対象を置き換える。 x を -2 に置き換えます。 Lean：`subst x`\n19. 具体的な数値を計算する。 負の数の平方を計算します。 Lean：`norm_num`\n20. 等しい対象を置き換える。 x を 2 に置き換えます。 Lean：`subst x`\n21. 具体的な数値を計算する。 正の数の平方を計算します。 Lean：`norm_num`"
