import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 24
Title "補題17.3：番号の部分集合の番号付け"

Introduction "部分集合の有限性、全単射による番号付け、要素数比較をまとめます。ここは講座と同様に既存の有限型の定理を利用する形式化です。"

/-- 補題17.3：番号の部分集合の番号付け。 -/
Statement (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  Hint "部分集合の有限性を局所インスタンスにします。"
  Hint (hidden := true) "入力例：`letI : Finite T := TextII.subsetFinite T`。変数名は画面に合わせてください。"
  letI : Finite T := TextII.subsetFinite T
  Hint "列挙データを構成します。"
  Hint (hidden := true) "入力例：`letI : Fintype T := Fintype.ofFinite T`。変数名は画面に合わせてください。"
  letI : Fintype T := Fintype.ofFinite T
  Hint "m として T の要素数を選び、番号付けの逆写像を与えます。"
  Hint (hidden := true) "入力例：`refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩
  Hint (strict := true) "部分集合の要素数比較を取り出します。"
  Hint (hidden := true) "入力例：`have hle := TextII.subsetCardLe T`。変数名は画面に合わせてください。"
  have hle := TextII.subsetCardLe T
  Hint "Fin n の要素数だけを n に置き換えます。"
  Hint (hidden := true) "入力例：`simp only [Fintype.card_fin] at hle`。変数名は画面に合わせてください。"
  simp only [Fintype.card_fin] at hle
  Hint "得られた不等式を使います。"
  Hint (hidden := true) "入力例：`exact hle`。変数名は画面に合わせてください。"
  exact hle
  Hint "真部分集合だと仮定します。"
  Hint (hidden := true) "入力例：`intro hT`。変数名は画面に合わせてください。"
  intro hT
  Hint (strict := true) "真部分集合の狭義不等式を取り出します。"
  Hint (hidden := true) "入力例：`have hlt := TextII.subsetCardLt T hT`。変数名は画面に合わせてください。"
  have hlt := TextII.subsetCardLt T hT
  Hint "Fin n の要素数だけを n に置き換えます。"
  Hint (hidden := true) "入力例：`simp only [Fintype.card_fin] at hlt`。変数名は画面に合わせてください。"
  simp only [Fintype.card_fin] at hlt
  Hint "得られた不等式を使います。"
  Hint (hidden := true) "入力例：`exact hlt`。変数名は画面に合わせてください。"
  exact hlt

NewTheorem TextII.subsetCardLt

Conclusion "補題17.3の結論を一つの命題として証明しました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 部分集合の有限性を局所インスタンスにします。 Lean：`letI : Finite T := TextII.subsetFinite T`\n2. 現在のゴールに対応する証明操作を行う。 列挙データを構成します。 Lean：`letI : Fintype T := Fintype.ofFinite T`\n3. 現在のゴールに対応する証明操作を行う。 m として T の要素数を選び、番号付けの逆写像を与えます。 Lean：`refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩`\n4. 後で利用する中間結果を証明する。 部分集合の要素数比較を取り出します。 Lean：`have hle := TextII.subsetCardLe T`\n5. 指定された規則で式を簡約する。 Fin n の要素数だけを n に置き換えます。 Lean：`simp only [Fintype.card_fin] at hle`\n6. 得られた証明を現在の結論に適用する。 得られた不等式を使います。 Lean：`exact hle`\n7. 仮定を置くか、任意の対象を固定する。 真部分集合だと仮定します。 Lean：`intro hT`\n8. 後で利用する中間結果を証明する。 真部分集合の狭義不等式を取り出します。 Lean：`have hlt := TextII.subsetCardLt T hT`\n9. 指定された規則で式を簡約する。 Fin n の要素数だけを n に置き換えます。 Lean：`simp only [Fintype.card_fin] at hlt`\n10. 得られた証明を現在の結論に適用する。 得られた不等式を使います。 Lean：`exact hlt`"
