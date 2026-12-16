import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 24
Title "番号の部分集合の番号付け"

Introduction "
部分集合の有限性、全単射による番号付け、要素数比較をまとめます。ここは講座と同様に既存の有限型の定理を利用する形式化です。
"

/-- 番号の部分集合の番号付け。 -/
Statement (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  Hint (strict := true) "部分集合の有限性を局所インスタンスにします。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Finite {T} := TextII.subsetFinite {T}`"
  letI : Finite T := TextII.subsetFinite T
  Hint (strict := true) "列挙データを構成します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Fintype {T} := Fintype.ofFinite {T}`"
  letI : Fintype T := Fintype.ofFinite T
  Hint (strict := true) "m として {T} の要素数を選び、番号付けの逆写像を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Fintype.card {T}, ⟨(Fintype.equivFin {T}).symm⟩, ?_, ?_⟩`"
  refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩
  Hint (strict := true) "部分集合の要素数比較を取り出します。途中で使う `Fintype.card ↑{T} ≤ Fintype.card (Fin {n})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hle := TextII.subsetCardLe {T}`"
  have hle := TextII.subsetCardLe T
  Hint (strict := true) "Fin {n} の要素数だけを {n} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Fintype.card_fin] at {hle}`"
  simp only [Fintype.card_fin] at hle
  Hint (strict := true) "目標は `Fintype.card ↑{T} ≤ {n}` です。得られた不等式を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hle}`"
  exact hle
  Hint (strict := true) "真部分集合だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hT`"
  intro hT
  Hint (strict := true) "真部分集合の狭義不等式を取り出します。途中で使う `Fintype.card ↑{T} < Fintype.card (Fin {n})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hlt := TextII.subsetCardLt {T} {hT}`"
  have hlt := TextII.subsetCardLt T hT
  Hint (strict := true) "Fin {n} の要素数だけを {n} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Fintype.card_fin] at {hlt}`"
  simp only [Fintype.card_fin] at hlt
  Hint (strict := true) "目標は `Fintype.card ↑{T} < {n}` です。得られた不等式を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hlt}`"
  exact hlt

NewTheorem TextII.subsetCardLt

Conclusion "
### 証明を振り返る
番号の一部だけを選んでも、それらには新しく連続した番号を振れます。一つでも元の番号を除けば、必要な番号の数は n 未満です。
"
