import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 15
Title "例15.1：区間 [1,4] の逆像"

Introduction "像と異なり新しい入力を選ばず、固定した入力の所属条件を変形します。"

/-- 例15.1：区間 [1,4] の逆像。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の入力 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "逆像・閉区間・和集合の所属を展開します。"
  Hint (hidden := true) "入力例：`change (1 ≤ x ^ 2 ∧ x ^ 2 ≤ 4) ↔ (-2 ≤ x ∧ x ≤ -1) ∨ (1 ≤ x ∧ x ≤ 2)`。変数名は画面に合わせてください。"
  change (1 ≤ x ^ 2 ∧ x ^ 2 ≤ 4) ↔ (-2 ≤ x ∧ x ≤ -1) ∨ (1 ≤ x ∧ x ≤ 2)
  Hint "平方の上下の不等式を一次不等式に変換します。"
  Hint (hidden := true) "入力例：`rw [TextII.oneLeSq x, TextII.sqLeTwo x]`。変数名は画面に合わせてください。"
  rw [TextII.oneLeSq x, TextII.sqLeTwo x]
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左側の条件を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "二つの範囲の選言と上下の境界を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨h, hl, hu⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨h, hl, hu⟩
  Hint "負の側か正の側かで場合分けします。"
  Hint (hidden := true) "入力例：`rcases h with hn | hp`。変数名は画面に合わせてください。"
  rcases h with hn | hp
  Hint "負の区間の所属を組み立てます。"
  Hint (hidden := true) "入力例：`exact Or.inl ⟨hl, hn⟩`。変数名は画面に合わせてください。"
  exact Or.inl ⟨hl, hn⟩
  Hint "正の区間の所属を組み立てます。"
  Hint (hidden := true) "入力例：`exact Or.inr ⟨hp, hu⟩`。変数名は画面に合わせてください。"
  exact Or.inr ⟨hp, hu⟩
  Hint "逆方向：二つの区間の和集合に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "どちらの区間に属するかを分けます。"
  Hint (hidden := true) "入力例：`rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  Hint "負の側では残りの上側の境界を証明します。"
  Hint (hidden := true) "入力例：`refine ⟨Or.inl hu, hl, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨Or.inl hu, hl, ?_⟩
  Hint "x ≤ -1 なら x ≤ 2 です。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "正の側では残りの下側の境界を証明します。"
  Hint (hidden := true) "入力例：`refine ⟨Or.inr hl, ?_, hu⟩`。変数名は画面に合わせてください。"
  refine ⟨Or.inr hl, ?_, hu⟩
  Hint "1 ≤ x なら -2 ≤ x です。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith


Conclusion "逆像は [-2,-1] と [1,2] の和集合です。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の入力 x を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 逆像・閉区間・和集合の所属を展開します。 Lean：`change (1 ≤ x ^ 2 ∧ x ^ 2 ≤ 4) ↔ (-2 ≤ x ∧ x ≤ -1) ∨ (1 ≤ x ∧ x ≤ 2)`\n4. 等式または同値を用いて書き換える。 平方の上下の不等式を一次不等式に変換します。 Lean：`rw [TextII.oneLeSq x, TextII.sqLeTwo x]`\n5. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 左側の条件を仮定します。 Lean：`intro h`\n7. 仮定を分解し、必要な証人や条件を取り出す。 二つの範囲の選言と上下の境界を取り出します。 Lean：`rcases h with ⟨h, hl, hu⟩`\n8. 仮定を分解し、必要な証人や条件を取り出す。 負の側か正の側かで場合分けします。 Lean：`rcases h with hn | hp`\n9. 得られた証明を現在の結論に適用する。 負の区間の所属を組み立てます。 Lean：`exact Or.inl ⟨hl, hn⟩`\n10. 得られた証明を現在の結論に適用する。 正の区間の所属を組み立てます。 Lean：`exact Or.inr ⟨hp, hu⟩`\n11. 仮定を置くか、任意の対象を固定する。 逆方向：二つの区間の和集合に属すると仮定します。 Lean：`intro h`\n12. 仮定を分解し、必要な証人や条件を取り出す。 どちらの区間に属するかを分けます。 Lean：`rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩`\n13. 現在のゴールに対応する証明操作を行う。 負の側では残りの上側の境界を証明します。 Lean：`refine ⟨Or.inl hu, hl, ?_⟩`\n14. 線形の等式・不等式から結論を導く。 x ≤ -1 なら x ≤ 2 です。 Lean：`linarith`\n15. 現在のゴールに対応する証明操作を行う。 正の側では残りの下側の境界を証明します。 Lean：`refine ⟨Or.inr hl, ?_, hu⟩`\n16. 線形の等式・不等式から結論を導く。 1 ≤ x なら -2 ≤ x です。 Lean：`linarith`"
