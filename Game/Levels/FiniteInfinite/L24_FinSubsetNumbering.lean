import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 24
Title "補題17.3：番号の部分集合の番号付け"

Introduction "部分集合の有限性、全単射による番号付け、要素数比較をまとめます。ここは講座と同様に既存の有限型の定理を利用する形式化です。"

/-- 補題17.3：番号の部分集合の番号付け。 -/
Statement (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  Hint "部分集合の有限性を局所インスタンスにします。"
  letI : Finite T := TextII.subsetFinite T
  Hint "列挙データを構成します。"
  letI : Fintype T := Fintype.ofFinite T
  Hint "m として T の要素数を選び、番号付けの逆写像を与えます。"
  refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩
  Hint "部分集合の要素数比較を取り出します。"
  have hle := TextII.subsetCardLe T
  Hint "Fin n の要素数だけを n に置き換えます。"
  simp only [Fintype.card_fin] at hle
  Hint "得られた不等式を使います。"
  exact hle
  Hint "真部分集合だと仮定します。"
  intro hT
  Hint "真部分集合の狭義不等式を取り出します。"
  have hlt := TextII.subsetCardLt T hT
  Hint "Fin n の要素数だけを n に置き換えます。"
  simp only [Fintype.card_fin] at hlt
  Hint "得られた不等式を使います。"
  exact hlt

NewTheorem TextII.subsetCardLt

Conclusion "補題17.3の結論を一つの命題として証明しました。"
