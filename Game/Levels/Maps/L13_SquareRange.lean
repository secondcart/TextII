import Game.Topics.Maps

World "Maps"
Level 13
Title "平方写像の像は非負の実数全体"

Introduction "平方写像の終域は実数全体ですが、像は非負の実数全体です。二方向の包含に対応する証明をします。"

/-- 平方写像の像は非負の実数全体。表示された命題を証明してください。 -/
Statement : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  Hint "集合の外延性を適用します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の実数 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "左辺を存在命題、右辺を非負条件に直します。"
  Hint (hidden := true) "入力例：`change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y`。変数名は画面に合わせてください。"
  change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y
  Hint "同値の両方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "像への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "値を与える入力 x を取り出します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x, hx⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x, hx⟩
  Hint (strict := true) "平方の非負性を用意します。"
  Hint (hidden := true) "入力例：`have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x`。変数名は画面に合わせてください。"
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "x² が y であることを使います。"
  Hint (hidden := true) "入力例：`rw [hx] at hnonneg`。変数名は画面に合わせてください。"
  rw [hx] at hnonneg
  Hint "非負性が得られました。"
  Hint (hidden := true) "入力例：`exact hnonneg`。変数名は画面に合わせてください。"
  exact hnonneg
  Hint "逆方向では y の非負性を仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "平方根を入力として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨Real.sqrt y, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨Real.sqrt y, ?_⟩
  Hint "非負実数の平方根を二乗すれば元に戻ります。"
  Hint (hidden := true) "入力例：`exact Real.sq_sqrt hy`。変数名は画面に合わせてください。"
  exact Real.sq_sqrt hy

NewTheorem Real.sq_sqrt

Conclusion "平方根という証人を選ぶことで、非負の実数は全て像に属すると分かります。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を適用します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の実数 y を取ります。 Lean：`intro y`\n3. 定義上等しい具体的な式に読み替える。 左辺を存在命題、右辺を非負条件に直します。 Lean：`change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y`\n4. 結論を構成する条件を個別に示す。 同値の両方向を証明します。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 像への所属を仮定します。 Lean：`intro hy`\n6. 仮定を分解し、必要な証人や条件を取り出す。 値を与える入力 x を取り出します。 Lean：`rcases hy with ⟨x, hx⟩`\n7. 後で利用する中間結果を証明する。 平方の非負性を用意します。 Lean：`have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x`\n8. 等式または同値を用いて書き換える。 x² が y であることを使います。 Lean：`rw [hx] at hnonneg`\n9. 得られた証明を現在の結論に適用する。 非負性が得られました。 Lean：`exact hnonneg`\n10. 仮定を置くか、任意の対象を固定する。 逆方向では y の非負性を仮定します。 Lean：`intro hy`\n11. 現在のゴールに対応する証明操作を行う。 平方根を入力として選びます。 Lean：`refine ⟨Real.sqrt y, ?_⟩`\n12. 得られた証明を現在の結論に適用する。 非負実数の平方根を二乗すれば元に戻ります。 Lean：`exact Real.sq_sqrt hy`"
