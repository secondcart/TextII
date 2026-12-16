import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 39
Title "三元集合と二元集合の間に全単射はない"

Introduction "
↥ は Finset をその元からなる型として使用する記法です。要素数の等号を Finset.card に書き換えます。
"

/-- 三元集合と二元集合の間に全単射はない。 -/
Statement {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  Hint (strict := true) "全単射が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全単射 e を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "二つの要素数の等号を得ます。途中で使う `Fintype.card ↥\{{a}, {b}, {c}} = Fintype.card ↥\{{a}, {b}}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := Fintype.card_congr {e}`"
  have heq := Fintype.card_congr e
  Hint (strict := true) "有限型の要素数を Finset.card へ変換します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Fintype.card_coe] at {heq}`"
  simp only [Fintype.card_coe] at heq
  Hint (strict := true) "前問の要素数を取得します。途中で使う `\{{a}, {b}, {c}}.card = 3 ∧ \{{a}, {b}}.card = 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hc := TextII.triplePairCards {a} {b} {c} {hab} {hac} {hbc}`"
  have hc := TextII.triplePairCards a b c hab hac hbc
  Hint (strict := true) "二つの要素数の等号に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hc} with ⟨h3, h2⟩`"
  rcases hc with ⟨h3, h2⟩
  Hint (strict := true) "3と2が等しいことに矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.triplePairCards Fintype.card_coe

Conclusion "
### 紙の証明
全単射が存在すれば、その定義域と終域の要素数は等しい。しかし a, b, c は互いに異なるので、左は 3 元、右は 2 元である。これらの個数が異なることから矛盾する。
"
