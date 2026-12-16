import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 13
Title "区間の像：負の平方根を選ぶ一般形"

Introduction "例15.1と演習15.5で同じ証明を使えるよう、0 ≤ s ≤ r の閉区間 [-r,s] の像を求めます。正の平方根は s を超える場合があるので、負の平方根を選びます。"

/-- 区間の像：負の平方根を選ぶ一般形。 -/
Statement (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "像と二つの閉区間の所属条件を展開します。"
  Hint (hidden := true) "入力例：`change (∃ x : ℝ, (-r ≤ x ∧ x ≤ s) ∧ x ^ 2 = y) ↔ (0 ≤ y ∧ y ≤ r ^ 2)`。変数名は画面に合わせてください。"
  change (∃ x : ℝ, (-r ≤ x ∧ x ≤ s) ∧ x ^ 2 = y) ↔ (0 ≤ y ∧ y ≤ r ^ 2)
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左から右：像への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "入力 x と上下の境界、出力の等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨x, ⟨hl, hu⟩, heq⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨x, ⟨hl, hu⟩, heq⟩
  Hint (strict := true) "x ≤ s ≤ r を使います。"
  Hint (hidden := true) "入力例：`have hur : x ≤ r := by linarith`。変数名は画面に合わせてください。"
  have hur : x ≤ r := by linarith
  Hint (strict := true) "平方の上界を一般定理で得ます。"
  Hint (hidden := true) "入力例：`have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩`。変数名は画面に合わせてください。"
  have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩
  Hint (strict := true) "平方は非負です。"
  Hint (hidden := true) "入力例：`have hn : 0 ≤ x ^ 2 := sq_nonneg x`。変数名は画面に合わせてください。"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "y の下界と上界を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "y は平方なので非負です。"
  Hint (hidden := true) "入力例：`nlinarith only [hn, heq]`。変数名は画面に合わせてください。"
  nlinarith only [hn, heq]
  Hint "平方の上界と等号から y の上界を得ます。"
  Hint (hidden := true) "入力例：`nlinarith only [hb, heq]`。変数名は画面に合わせてください。"
  nlinarith only [hb, heq]
  Hint "右から左：y が閉区間に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "y の非負性と上界を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨hy0, hyr⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨hy0, hyr⟩
  Hint (strict := true) "平方根は非負です。"
  Hint (hidden := true) "入力例：`have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y`。変数名は画面に合わせてください。"
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  Hint (strict := true) "y が非負なので平方根の二乗は y です。"
  Hint (hidden := true) "入力例：`have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0`。変数名は画面に合わせてください。"
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  Hint (strict := true) "負の平方根の平方も r² 以下です。"
  Hint (hidden := true) "入力例：`have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]`。変数名は画面に合わせてください。"
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  Hint (strict := true) "負の平方根の上下の境界を得ます。"
  Hint (hidden := true) "入力例：`have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb`。変数名は画面に合わせてください。"
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  Hint "証人に負の平方根を選び、残る上界と出力の等号を示します。"
  Hint (hidden := true) "入力例：`refine ⟨-Real.sqrt y, ⟨hx.1, ?_⟩, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨-Real.sqrt y, ⟨hx.1, ?_⟩, ?_⟩
  Hint "負の平方根は 0 以下で、s は非負です。"
  Hint (hidden := true) "入力例：`linarith only [hroot, hs]`。変数名は画面に合わせてください。"
  linarith only [hroot, hs]
  Hint "負の平方根の平方は y です。"
  Hint (hidden := true) "入力例：`nlinarith only [hsq]`。変数名は画面に合わせてください。"
  nlinarith only [hsq]

NewTheorem TextII.sqLeTwo TextII.oneLeSq

Conclusion "選んだ証人が指定した区間に属することまで証明しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の出力 y を取ります。 Lean：`intro y`\n3. 定義上等しい具体的な式に読み替える。 像と二つの閉区間の所属条件を展開します。 Lean：`change (∃ x : ℝ, (-r ≤ x ∧ x ≤ s) ∧ x ^ 2 = y) ↔ (0 ≤ y ∧ y ≤ r ^ 2)`\n4. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 左から右：像への所属を仮定します。 Lean：`intro h`\n6. 仮定を分解し、必要な証人や条件を取り出す。 入力 x と上下の境界、出力の等号を取り出します。 Lean：`rcases h with ⟨x, ⟨hl, hu⟩, heq⟩`\n7. 後で利用する中間結果を証明する。 x ≤ s ≤ r を使います。 Lean：`have hur : x ≤ r := by linarith`\n8. 後で利用する中間結果を証明する。 平方の上界を一般定理で得ます。 Lean：`have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩`\n9. 後で利用する中間結果を証明する。 平方は非負です。 Lean：`have hn : 0 ≤ x ^ 2 := sq_nonneg x`\n10. 結論を構成する条件を個別に示す。 y の下界と上界を証明します。 Lean：`constructor`\n11. 多項式の等式・不等式から結論を導く。 y は平方なので非負です。 Lean：`nlinarith only [hn, heq]`\n12. 多項式の等式・不等式から結論を導く。 平方の上界と等号から y の上界を得ます。 Lean：`nlinarith only [hb, heq]`\n13. 仮定を置くか、任意の対象を固定する。 右から左：y が閉区間に属すると仮定します。 Lean：`intro h`\n14. 仮定を分解し、必要な証人や条件を取り出す。 y の非負性と上界を取り出します。 Lean：`rcases h with ⟨hy0, hyr⟩`\n15. 後で利用する中間結果を証明する。 平方根は非負です。 Lean：`have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y`\n16. 後で利用する中間結果を証明する。 y が非負なので平方根の二乗は y です。 Lean：`have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0`\n17. 後で利用する中間結果を証明する。 負の平方根の平方も r² 以下です。 Lean：`have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]`\n18. 後で利用する中間結果を証明する。 負の平方根の上下の境界を得ます。 Lean：`have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb`\n19. 現在のゴールに対応する証明操作を行う。 証人に負の平方根を選び、残る上界と出力の等号を示します。 Lean：`refine ⟨-Real.sqrt y, ⟨hx.1, ?_⟩, ?_⟩`\n20. 線形の等式・不等式から結論を導く。 負の平方根は 0 以下で、s は非負です。 Lean：`linarith only [hroot, hs]`\n21. 多項式の等式・不等式から結論を導く。 負の平方根の平方は y です。 Lean：`nlinarith only [hsq]`"
