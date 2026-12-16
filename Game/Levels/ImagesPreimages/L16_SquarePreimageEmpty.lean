import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 16
Title "負の区間の逆像は空集合"

Introduction "どの実数も負の平方を持たないので、負の区間に到達する入力は存在しません。"

/-- 負の区間の逆像は空集合。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "左辺は平方の条件、右辺は空集合への所属です。"
  Hint (hidden := true) "入力例：`change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False`。変数名は画面に合わせてください。"
  change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左側の条件を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "平方の非負性と x² ≤ -1 は矛盾します。"
  Hint (hidden := true) "入力例：`linarith [h.2, sq_nonneg x]`。変数名は画面に合わせてください。"
  linarith [h.2, sq_nonneg x]
  Hint "逆方向：False を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "矛盾から任意の命題が従います。"
  Hint (hidden := true) "入力例：`exact False.elim h`。変数名は画面に合わせてください。"
  exact False.elim h


Conclusion "逆像は空集合になる場合もあります。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の入力 x を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 左辺は平方の条件、右辺は空集合への所属です。 Lean：`change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False`\n4. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 左側の条件を仮定します。 Lean：`intro h`\n6. 線形の等式・不等式から結論を導く。 平方の非負性と x² ≤ -1 は矛盾します。 Lean：`linarith [h.2, sq_nonneg x]`\n7. 仮定を置くか、任意の対象を固定する。 逆方向：False を仮定します。 Lean：`intro h`\n8. 得られた証明を現在の結論に適用する。 矛盾から任意の命題が従います。 Lean：`exact False.elim h`"
