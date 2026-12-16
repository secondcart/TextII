import Game.Topics.SetFamilies

World "SetFamilies"
Level 18
Title "任意の正の実数より小さい 1/n を選ぶ"

Introduction "1/r より大きい正の自然数 n を選びます。正の分母を払うと 1 < n*r になり、これを 1/n < r に戻します。分母の正性を忘れないでください。"

/-- 任意の正の実数より小さい 1/n を選ぶ。表示された命題を証明してください。 -/
Statement (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩` で添字を選びます。"
  rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n` で分母の正性を得ます。"
  have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn` で正の r を払います。"
  have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨n, ?_⟩` で証人を指定します。"
  refine ⟨n, ?_⟩
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change 1 / (n.val : ℝ) < r` で半径の定義を展開します。"
  change 1 / (n.val : ℝ) < r
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply (div_lt_iff₀ hnpos).mpr` で分母を払った目標に変えます。"
  apply (div_lt_iff₀ hnpos).mpr
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [mul_comm r (n.val : ℝ)]` で積の順序を仮定に合わせます。"
  rw [mul_comm r (n.val : ℝ)]
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hmul}` で不等式を示します。"
  exact hmul

NewTheorem div_lt_iff₀ mul_comm TextII.radiusPos

Conclusion "正の実数のどんな小さな幅に対しても、それより小さい 1/n を選べます。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩`\n2. 後で利用する中間結果を証明する。 Lean：`have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n`\n3. 後で利用する中間結果を証明する。 Lean：`have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn`\n4. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨n, ?_⟩`\n5. 定義上等しい具体的な式に読み替える。 Lean：`change 1 / (n.val : ℝ) < r`\n6. 結論を導く定理の前提を新たな目標とする。 Lean：`apply (div_lt_iff₀ hnpos).mpr`\n7. 等式または同値を用いて書き換える。 Lean：`rw [mul_comm r (n.val : ℝ)]`\n8. 得られた証明を現在の結論に適用する。 Lean：`exact hmul`"
