import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 24
Title "選んだ番号を振り直す"

Introduction "
`Fin n` の番号をいくつか選んで T とします。選んだ番号が飛び飛びでも、欠番なく振り直せますか。第5問の番号付けと第21・23問の比較を一つにまとめます。
"

/-- 選んだ番号を振り直す。 -/
Statement (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  Hint (strict := true) "部分集合の有限性を局所インスタンスにします。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Finite {T} := TextII.subsetFinite {T}`"
  letI : Finite T := TextII.subsetFinite T
  Hint (strict := true) "列挙データを構成します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Fintype {T} := Fintype.ofFinite {T}`"
  letI : Fintype T := Fintype.ofFinite T
  Hint "要素数と番号付けの向きに注目しましょう。番号から元へ戻るにはどちらの写像を使いますか。"
  Hint (hidden := true) "入力例　`refine ⟨Fintype.card {T}, ⟨(Fintype.equivFin {T}).symm⟩, ?_, ?_⟩`"
  refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩
  Hint (strict := true) "部分集合の要素数比較を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hle := TextII.subsetCardLe {T}`"
  have hle := TextII.subsetCardLe T
  Hint "`Fin {n}` の要素数だけを {n} に置き換えます。"
  Hint (hidden := true) "入力例　`simp only [Fintype.card_fin] at {hle}`"
  simp only [Fintype.card_fin] at hle
  Hint "目標は `Fintype.card ↑{T} ≤ {n}` です。得られた不等式を使います。"
  Hint (hidden := true) "入力例　`exact {hle}`"
  exact hle
  Hint "真部分集合だと仮定します。"
  Hint (hidden := true) "入力例　`intro hT`"
  intro hT
  Hint (strict := true) "真部分集合の狭義不等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hlt := TextII.subsetCardLt {T} {hT}`"
  have hlt := TextII.subsetCardLt T hT
  Hint "`Fin {n}` の要素数だけを {n} に置き換えます。"
  Hint (hidden := true) "入力例　`simp only [Fintype.card_fin] at {hlt}`"
  simp only [Fintype.card_fin] at hlt
  Hint "目標は `Fintype.card ↑{T} < {n}` です。得られた不等式を使います。"
  Hint (hidden := true) "入力例　`exact {hlt}`"
  exact hlt

NewTheorem TextII.subsetCardLt

Conclusion "
### 証明を振り返る
選んだ番号には欠番があっても、新しく振り直した番号の個数は n 以下です。もとの番号を一つでも除けば n 未満です。列挙と番号付けには、第5問と同じく古典的選択を使う `Fintype.ofFinite` と `Fintype.equivFin` を用いました。
"
