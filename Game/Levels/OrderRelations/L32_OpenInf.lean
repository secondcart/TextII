import Game.Topics.OrderRelations

World "OrderRelations"
Level 32
Title "開区間 (0,1) の下限は0"

Introduction "上限の証明を反転して下限を示します。"

/-- 開区間 (0,1) の下限は0。表示された命題を証明してください。 -/
Statement : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  Hint "下界性と最大性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "区間内の任意の x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "0 < x から 0 ≤ x が従います。"
  Hint (hidden := true) "入力例：`exact le_of_lt hx.1`。変数名は画面に合わせてください。"
  exact le_of_lt hx.1
  Hint "任意の下界 l を取ります。"
  Hint (hidden := true) "入力例：`intro l hl`。変数名は画面に合わせてください。"
  intro l hl
  Hint "l ≤ 0 でないと仮定します。"
  Hint (hidden := true) "入力例：`by_contra h`。変数名は画面に合わせてください。"
  by_contra h
  Hint (strict := true) "l は正です。"
  Hint (hidden := true) "入力例：`have hp : 0 < l := lt_of_not_ge h`。変数名は画面に合わせてください。"
  have hp : 0 < l := lt_of_not_ge h
  Hint (strict := true) "1-l は 1 未満です。"
  Hint (hidden := true) "入力例：`have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp`。変数名は画面に合わせてください。"
  have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp
  Hint "1-l より大きい区間内の点を取ります。"
  Hint (hidden := true) "入力例：`rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩`。変数名は画面に合わせてください。"
  rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩
  Hint (strict := true) "点を 1-x に反転します。"
  Hint (hidden := true) "入力例：`have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx`。変数名は画面に合わせてください。"
  have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx
  Hint (strict := true) "下界の性質を使います。"
  Hint (hidden := true) "入力例：`have hle : l ≤ 1 - x := hl _ hy`。変数名は画面に合わせてください。"
  have hle : l ≤ 1 - x := hl _ hy
  Hint "反転した点は l より小さく矛盾です。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem sub_lt_self TextII.reflectInterval

Conclusion "下限 0 も区間に属しません。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 下界性と最大性に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 区間内の任意の x を取ります。 Lean：`intro x hx`\n3. 得られた証明を現在の結論に適用する。 0 < x から 0 ≤ x が従います。 Lean：`exact le_of_lt hx.1`\n4. 仮定を置くか、任意の対象を固定する。 任意の下界 l を取ります。 Lean：`intro l hl`\n5. 結論の否定を仮定して矛盾を導く。 l ≤ 0 でないと仮定します。 Lean：`by_contra h`\n6. 後で利用する中間結果を証明する。 l は正です。 Lean：`have hp : 0 < l := lt_of_not_ge h`\n7. 後で利用する中間結果を証明する。 1-l は 1 未満です。 Lean：`have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp`\n8. 仮定を分解し、必要な証人や条件を取り出す。 1-l より大きい区間内の点を取ります。 Lean：`rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩`\n9. 後で利用する中間結果を証明する。 点を 1-x に反転します。 Lean：`have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx`\n10. 後で利用する中間結果を証明する。 下界の性質を使います。 Lean：`have hle : l ≤ 1 - x := hl _ hy`\n11. 線形の等式・不等式から結論を導く。 反転した点は l より小さく矛盾です。 Lean：`linarith`"
