import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 12
Title "準備：半径1の下界"

Introduction "平方が1以上となる範囲を準備します。"

/-- 準備：半径1の下界。 -/
Statement (x : ℝ) : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  Hint (strict := true) "一般定理に r=1 を代入します。"
  Hint (hidden := true) "入力例：`have h := TextII.boundLeSq x 1 (by norm_num)`。変数名は画面に合わせてください。"
  have h := TextII.boundLeSq x 1 (by norm_num)
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num` で、定数の二乗だけを計算します。"
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [hone] at h` で、変数の二乗には触れずに 1 の二乗だけを書き換えます。"
  rw [hone] at h
  Hint "得られた同値関係を使います。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h


Conclusion "次の逆像の計算で使います。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 一般定理に r=1 を代入します。 Lean：`have h := TextII.boundLeSq x 1 (by norm_num)`\n2. 後で利用する中間結果を証明する。 Lean：`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num`\n3. 等式または同値を用いて書き換える。 Lean：`rw [hone] at h`\n4. 得られた証明を現在の結論に適用する。 得られた同値関係を使います。 Lean：`exact h`"
