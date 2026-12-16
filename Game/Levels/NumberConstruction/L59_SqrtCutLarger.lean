import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 59
Title "平方根の切断には最大元がない"

Introduction "平方根の切断には最大元がない。定義と既習の定理を一つずつ使いましょう。"

/-- 平方根の切断には最大元がない。 -/
Statement : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  Hint "任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro q hq`。変数名は画面に合わせてください。"
  intro q hq
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change q ≤ 0 ∨ q ^ 2 < 2 at hq`。変数名は画面に合わせてください。"
  change q ≤ 0 ∨ q ^ 2 < 2 at hq
  Hint (strict := true) "非正か正かで場合分けします。"
  Hint (hidden := true) "入力例：`by_cases h : q ≤ 0`。変数名は画面に合わせてください。"
  by_cases h : q ≤ 0
  Hint "非正なら1を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨1, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨1, ?_, ?_⟩
  Hint "1の平方は2未満です。"
  Hint (hidden := true) "入力例：`change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2`。変数名は画面に合わせてください。"
  change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2
  Hint "計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num
  Hint "1は q より大きいです。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint (strict := true) "正の場合は更新式を選びます。"
  Hint (hidden := true) "入力例：`have hp : 0 < q := lt_of_not_ge h`。変数名は画面に合わせてください。"
  have hp : 0 < q := lt_of_not_ge h
  Hint (strict := true) "平方の条件を取り出します。"
  Hint (hidden := true) "入力例：`have hs := hq.resolve_left h`。変数名は画面に合わせてください。"
  have hs := hq.resolve_left h
  Hint "更新式を証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.sqrtStep q, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change TextII.sqrtStep q ≤ 0 ∨ (TextII.sqrtStep q) ^ 2 < 2`。変数名は画面に合わせてください。"
  change TextII.sqrtStep q ≤ 0 ∨ (TextII.sqrtStep q) ^ 2 < 2
  Hint "平方の評価を使います。"
  Hint (hidden := true) "入力例：`exact Or.inr (TextII.sqrtStepBelow q hp hs)`。変数名は画面に合わせてください。"
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  Hint "更新式は元より大きいです。"
  Hint (hidden := true) "入力例：`exact TextII.sqrtStepLarger q hp hs`。変数名は画面に合わせてください。"
  exact TextII.sqrtStepLarger q hp hs

NewTheorem TextII.sqrtStepBelow

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の元を取ります。 Lean：`intro q hq`\n2. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change q ≤ 0 ∨ q ^ 2 < 2 at hq`\n3. 命題の真偽で場合分けする。 非正か正かで場合分けします。 Lean：`by_cases h : q ≤ 0`\n4. 現在のゴールに対応する証明操作を行う。 非正なら1を選びます。 Lean：`refine ⟨1, ?_, ?_⟩`\n5. 定義上等しい具体的な式に読み替える。 1の平方は2未満です。 Lean：`change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2`\n6. 具体的な数値を計算する。 計算します。 Lean：`norm_num`\n7. 線形の等式・不等式から結論を導く。 1は q より大きいです。 Lean：`linarith`\n8. 後で利用する中間結果を証明する。 正の場合は更新式を選びます。 Lean：`have hp : 0 < q := lt_of_not_ge h`\n9. 後で利用する中間結果を証明する。 平方の条件を取り出します。 Lean：`have hs := hq.resolve_left h`\n10. 現在のゴールに対応する証明操作を行う。 更新式を証人にします。 Lean：`refine ⟨TextII.sqrtStep q, ?_, ?_⟩`\n11. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change TextII.sqrtStep q ≤ 0 ∨ (TextII.sqrtStep q) ^ 2 < 2`\n12. 得られた証明を現在の結論に適用する。 平方の評価を使います。 Lean：`exact Or.inr (TextII.sqrtStepBelow q hp hs)`\n13. 得られた証明を現在の結論に適用する。 更新式は元より大きいです。 Lean：`exact TextII.sqrtStepLarger q hp hs`"
