import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 9
Title "平方の上界と区間の同値"

Introduction "講座の補助定理 sqLeBound を、二つの境界を別々に示した後にまとめます。"

/-- 平方の上界と区間の同値。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "平方の上界を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "下側と上側の境界を別々に証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "第7問の定理で下側を証明します。"
  Hint (hidden := true) "入力例：`exact TextII.sqLeLower x r hr h`。変数名は画面に合わせてください。"
  exact TextII.sqLeLower x r hr h
  Hint "第8問の定理で上側を証明します。"
  Hint (hidden := true) "入力例：`exact TextII.sqLeUpper x r hr h`。変数名は画面に合わせてください。"
  exact TextII.sqLeUpper x r hr h
  Hint "逆方向：区間への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "二つの境界を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨hl, hu⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨hl, hu⟩
  Hint (strict := true) "下側の境界から x+r の非負性を得ます。"
  Hint (hidden := true) "入力例：`have h1 : 0 ≤ x + r := by linarith`。変数名は画面に合わせてください。"
  have h1 : 0 ≤ x + r := by linarith
  Hint (strict := true) "上側の境界から r-x の非負性を得ます。"
  Hint (hidden := true) "入力例：`have h2 : 0 ≤ r - x := by linarith`。変数名は画面に合わせてください。"
  have h2 : 0 ≤ r - x := by linarith
  Hint (strict := true) "二つの非負の因子の積は非負です。"
  Hint (hidden := true) "入力例：`have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2`。変数名は画面に合わせてください。"
  have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2
  Hint "積は r²-x² に等しいので目的の不等式が従います。"
  Hint (hidden := true) "入力例：`nlinarith only [hp]`。変数名は画面に合わせてください。"
  nlinarith only [hp]

NewTheorem TextII.sqLeLower TextII.sqLeUpper

Conclusion "平方の不等式を一次不等式に変換できます。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 平方の上界を仮定します。 Lean：`intro h`\n3. 結論を構成する条件を個別に示す。 下側と上側の境界を別々に証明します。 Lean：`constructor`\n4. 得られた証明を現在の結論に適用する。 第7問の定理で下側を証明します。 Lean：`exact TextII.sqLeLower x r hr h`\n5. 得られた証明を現在の結論に適用する。 第8問の定理で上側を証明します。 Lean：`exact TextII.sqLeUpper x r hr h`\n6. 仮定を置くか、任意の対象を固定する。 逆方向：区間への所属を仮定します。 Lean：`intro h`\n7. 仮定を分解し、必要な証人や条件を取り出す。 二つの境界を取り出します。 Lean：`rcases h with ⟨hl, hu⟩`\n8. 後で利用する中間結果を証明する。 下側の境界から x+r の非負性を得ます。 Lean：`have h1 : 0 ≤ x + r := by linarith`\n9. 後で利用する中間結果を証明する。 上側の境界から r-x の非負性を得ます。 Lean：`have h2 : 0 ≤ r - x := by linarith`\n10. 後で利用する中間結果を証明する。 二つの非負の因子の積は非負です。 Lean：`have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2`\n11. 多項式の等式・不等式から結論を導く。 積は r²-x² に等しいので目的の不等式が従います。 Lean：`nlinarith only [hp]`"
