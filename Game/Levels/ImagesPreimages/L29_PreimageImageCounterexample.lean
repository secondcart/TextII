import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 29
Title "演習15.4-B：等号が成立しない例"

Introduction "平方写像で S を 1 だけの一点集合とします。1 と -1 は同じ値を取るため、像の逆像には -1 も含まれます。"

/-- 演習15.4-B：等号が成立しない例。 -/
Statement : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  Hint "像の逆像が元の一点集合と等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "入力 1 を証人にすると -1 も像の逆像に属します。"
  Hint (hidden := true) "入力例：`have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' (\\{1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩`。変数名は画面に合わせてください。"
  have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩
  Hint "仮定した集合の等号で一点集合への所属に書き換えます。"
  Hint (hidden := true) "入力例：`rw [h] at hx`。変数名は画面に合わせてください。"
  rw [h] at hx
  Hint (strict := true) "一点集合への所属から等号を得ます。"
  Hint (hidden := true) "入力例：`have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx`。変数名は画面に合わせてください。"
  have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx
  Hint "-1 = 1 は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at hbad`。変数名は画面に合わせてください。"
  norm_num at hbad


Conclusion "像の逆像には元の集合になかった入力が追加されることがあります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 像の逆像が元の一点集合と等しいと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 入力 1 を証人にすると -1 も像の逆像に属します。 Lean：`have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩`\n3. 等式または同値を用いて書き換える。 仮定した集合の等号で一点集合への所属に書き換えます。 Lean：`rw [h] at hx`\n4. 後で利用する中間結果を証明する。 一点集合への所属から等号を得ます。 Lean：`have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx`\n5. 具体的な数値を計算する。 -1 = 1 は矛盾です。 Lean：`norm_num at hbad`"
