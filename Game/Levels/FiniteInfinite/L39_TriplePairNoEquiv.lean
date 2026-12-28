import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 39
Title "三元集合と二元集合の間に全単射はない"

Introduction "
第38問で得た二つの個数を、全単射が存在しない証明にどう使えますか。`↥S` は有限集合 S をその元からなる型として読む記法です。`Fintype.card_coe` で型の要素数を集合の要素数に直せます。
"

/-- 三元集合と二元集合の間に全単射はない。 -/
Statement {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  Hint "全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "全単射 e を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "二つの要素数の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := Fintype.card_congr {e}`"
  have heq := Fintype.card_congr e
  Hint "有限型の要素数を `Finset.card` へ変換します。"
  Hint (hidden := true) "入力例　`simp only [Fintype.card_coe] at {heq}`"
  simp only [Fintype.card_coe] at heq
  Hint (strict := true) "第38問の `TextII.triplePairCards` で、両方の集合の要素数を確かめましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hc := TextII.triplePairCards {a} {b} {c} {hab} {hac} {hbc}`"
  have hc := TextII.triplePairCards a b c hab hac hbc
  Hint "二つの要素数の等号に分けます。"
  Hint (hidden := true) "入力例　`rcases {hc} with ⟨h3, h2⟩`"
  rcases hc with ⟨h3, h2⟩
  Hint "要素数が等しいことは、二つの具体的な個数と両立しますか。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.triplePairCards Fintype.card_coe

Conclusion "
### 紙の証明
全単射があれば第18問から二つの有限集合の要素数は一致します。第38問で求めた個数を代入すると 3 = 2 となり矛盾します。したがって全単射は存在しません。
"
