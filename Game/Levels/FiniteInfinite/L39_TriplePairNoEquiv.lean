import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 39
Title "演習17.8-B：三元集合と二元集合の間に全単射はない"

Introduction "↥ は Finset をその元からなる型として使用する記法です。要素数の等号を Finset.card に書き換えます。"

/-- 演習17.8-B：三元集合と二元集合の間に全単射はない。 -/
Statement {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  Hint "全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "全単射 e を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint (strict := true) "二つの要素数の等号を得ます。"
  Hint (hidden := true) "入力例：`have heq := Fintype.card_congr e`。変数名は画面に合わせてください。"
  have heq := Fintype.card_congr e
  Hint "有限型の要素数を Finset.card へ変換します。"
  Hint (hidden := true) "入力例：`simp only [Fintype.card_coe] at heq`。変数名は画面に合わせてください。"
  simp only [Fintype.card_coe] at heq
  Hint (strict := true) "前問の要素数を取得します。"
  Hint (hidden := true) "入力例：`have hc := TextII.triplePairCards a b c hab hac hbc`。変数名は画面に合わせてください。"
  have hc := TextII.triplePairCards a b c hab hac hbc
  Hint "二つの要素数の等号に分けます。"
  Hint (hidden := true) "入力例：`rcases hc with ⟨h3, h2⟩`。変数名は画面に合わせてください。"
  rcases hc with ⟨h3, h2⟩
  Hint "3と2が等しいことに矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.triplePairCards Fintype.card_coe

Conclusion "具体的な集合でも全単射がないことを証明しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全単射が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 全単射 e を取り出します。 Lean：`rcases h with ⟨e⟩`\n3. 後で利用する中間結果を証明する。 二つの要素数の等号を得ます。 Lean：`have heq := Fintype.card_congr e`\n4. 指定された規則で式を簡約する。 有限型の要素数を Finset.card へ変換します。 Lean：`simp only [Fintype.card_coe] at heq`\n5. 後で利用する中間結果を証明する。 前問の要素数を取得します。 Lean：`have hc := TextII.triplePairCards a b c hab hac hbc`\n6. 仮定を分解し、必要な証人や条件を取り出す。 二つの要素数の等号に分けます。 Lean：`rcases hc with ⟨h3, h2⟩`\n7. 整数・自然数の線形算術を確認する。 3と2が等しいことに矛盾します。 Lean：`omega`"
