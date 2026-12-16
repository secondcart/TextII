import Game.Topics.OrderRelations

World "OrderRelations"
Level 29
Title "開区間：上界候補より大きい点を作る"

Introduction "u が負の場合もあるので max u 0 を使います。中点を選ぶ数学的な理由を考えます。"

/-- 開区間：上界候補より大きい点を作る。表示された命題を証明してください。 -/
Statement (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  Hint (strict := true) "0 と u の大きい方は非負です。"
  Hint (hidden := true) "入力例：`have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0`。変数名は画面に合わせてください。"
  have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0
  Hint (strict := true) "その値は u 以上です。"
  Hint (hidden := true) "入力例：`have h1 : u ≤ max u 0 := le_max_left u 0`。変数名は画面に合わせてください。"
  have h1 : u ≤ max u 0 := le_max_left u 0
  Hint (strict := true) "0 は 1 より小さいという既存定理を使います。"
  Hint (hidden := true) "入力例：`have hz : (0 : ℝ) < 1 := zero_lt_one`。変数名は画面に合わせてください。"
  have hz : (0 : ℝ) < 1 := zero_lt_one
  Hint (strict := true) "u も 0 も 1 未満なので最大値も 1 未満です。"
  Hint (hidden := true) "入力例：`have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩`。変数名は画面に合わせてください。"
  have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩
  Hint "最大値と 1 の中点を証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩
  Hint "開区間への所属を二つの不等式に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "中点が正であることを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "中点が 1 より小さいことを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "中点は u より大きいことを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem le_max_right le_max_left max_lt_iff zero_lt_one TextII.singletonInf

Conclusion "この点は u が上界でないことの反例になります。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 0 と u の大きい方は非負です。 Lean：`have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0`\n2. 後で利用する中間結果を証明する。 その値は u 以上です。 Lean：`have h1 : u ≤ max u 0 := le_max_left u 0`\n3. 後で利用する中間結果を証明する。 0 は 1 より小さいという既存定理を使います。 Lean：`have hz : (0 : ℝ) < 1 := zero_lt_one`\n4. 後で利用する中間結果を証明する。 u も 0 も 1 未満なので最大値も 1 未満です。 Lean：`have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩`\n5. 現在のゴールに対応する証明操作を行う。 最大値と 1 の中点を証人に選びます。 Lean：`refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩`\n6. 結論を構成する条件を個別に示す。 開区間への所属を二つの不等式に分けます。 Lean：`constructor`\n7. 線形の等式・不等式から結論を導く。 中点が正であることを示します。 Lean：`linarith`\n8. 線形の等式・不等式から結論を導く。 中点が 1 より小さいことを示します。 Lean：`linarith`\n9. 線形の等式・不等式から結論を導く。 中点は u より大きいことを示します。 Lean：`linarith`"
