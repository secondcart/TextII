import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 39
Title "演習17.8-B：三元集合と二元集合の間に全単射はない"

Introduction "↥ は Finset をその元からなる型として使用する記法です。要素数の等号を Finset.card に書き換えます。"

/-- 演習17.8-B：三元集合と二元集合の間に全単射はない。 -/
Statement {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  Hint "全単射が存在すると仮定します。"
  intro h
  Hint "全単射 e を取り出します。"
  rcases h with ⟨e⟩
  Hint "二つの要素数の等号を得ます。"
  have heq := Fintype.card_congr e
  Hint "有限型の要素数を Finset.card へ変換します。"
  simp only [Fintype.card_coe] at heq
  Hint "前問の要素数を取得します。"
  have hc := TextII.triplePairCards a b c hab hac hbc
  Hint "二つの要素数の等号に分けます。"
  rcases hc with ⟨h3, h2⟩
  Hint "3と2が等しいことに矛盾します。"
  omega

NewTheorem TextII.triplePairCards Fintype.card_coe

Conclusion "具体的な集合でも全単射がないことを証明しました。"
