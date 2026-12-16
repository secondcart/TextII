import Game.Topics.OrderRelations

World "OrderRelations"
Level 30
Title "開区間 (0,1) の上限は1"

Introduction "上限 1 は区間に属しません。上界の最小性を反例で確認します。"

/-- 開区間 (0,1) の上限は1。表示された命題を証明してください。 -/
Statement : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  Hint "上界性と最小性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "区間内の任意の x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "x < 1 から x ≤ 1 が従います。"
  Hint (hidden := true) "入力例：`exact le_of_lt hx.2`。変数名は画面に合わせてください。"
  exact le_of_lt hx.2
  Hint "任意の上界 u を取ります。"
  Hint (hidden := true) "入力例：`intro u hu`。変数名は画面に合わせてください。"
  intro u hu
  Hint "1 ≤ u でないと仮定します。"
  Hint (hidden := true) "入力例：`by_contra h`。変数名は画面に合わせてください。"
  by_contra h
  Hint (strict := true) "u は 1 より小さくなります。"
  Hint (hidden := true) "入力例：`have hu1 : u < 1 := lt_of_not_ge h`。変数名は画面に合わせてください。"
  have hu1 : u < 1 := lt_of_not_ge h
  Hint "区間内に u より大きな点を構成します。"
  Hint (hidden := true) "入力例：`rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩`。変数名は画面に合わせてください。"
  rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩
  Hint (strict := true) "u が上界なら x は u 以下です。"
  Hint (hidden := true) "入力例：`have hle : x ≤ u := hu x hx`。変数名は画面に合わせてください。"
  have hle : x ≤ u := hu x hx
  Hint "二つの不等式は矛盾します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem lt_of_not_ge TextII.intervalWitness

Conclusion "上限は集合に属する必要がないことが分かります。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 上界性と最小性に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 区間内の任意の x を取ります。 Lean：`intro x hx`\n3. 得られた証明を現在の結論に適用する。 x < 1 から x ≤ 1 が従います。 Lean：`exact le_of_lt hx.2`\n4. 仮定を置くか、任意の対象を固定する。 任意の上界 u を取ります。 Lean：`intro u hu`\n5. 結論の否定を仮定して矛盾を導く。 1 ≤ u でないと仮定します。 Lean：`by_contra h`\n6. 後で利用する中間結果を証明する。 u は 1 より小さくなります。 Lean：`have hu1 : u < 1 := lt_of_not_ge h`\n7. 仮定を分解し、必要な証人や条件を取り出す。 区間内に u より大きな点を構成します。 Lean：`rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩`\n8. 後で利用する中間結果を証明する。 u が上界なら x は u 以下です。 Lean：`have hle : x ≤ u := hu x hx`\n9. 線形の等式・不等式から結論を導く。 二つの不等式は矛盾します。 Lean：`linarith`"
