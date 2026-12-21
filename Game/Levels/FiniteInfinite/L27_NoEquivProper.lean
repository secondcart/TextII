import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 27
Title "有限集合は真部分集合と全単射にならない"

Introduction "
第23問の厳密な不等式と第18問の等式は同時に成り立つでしょうか。有限な型から真部分集合への全単射を仮定して、二通りに要素数を比べます。
"

/-- 有限集合は真部分集合と全単射にならない。 -/
Statement {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  Hint "全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "全単射 e を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "{α} の列挙データを局所的に構成します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Fintype {α} := Fintype.ofFinite {α}`"
  letI : Fintype α := Fintype.ofFinite α
  Hint (strict := true) "{S} の有限性を登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Finite {S} := TextII.subsetFinite {S}`"
  letI : Finite S := TextII.subsetFinite S
  Hint (strict := true) "{S} の列挙データを構成します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Fintype {S} := Fintype.ofFinite {S}`"
  letI : Fintype S := Fintype.ofFinite S
  Hint (strict := true) "真部分集合の狭義不等式を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hlt := TextII.subsetCardLt {S} {hS}`"
  have hlt := TextII.subsetCardLt S hS
  Hint (strict := true) "全単射による要素数の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := Fintype.card_congr {e}`"
  have heq := Fintype.card_congr e
  Hint "狭義不等式と等号は矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.rangeFinite

Conclusion "
### 紙の証明
全体が有限なら、第23問から真部分集合 S の要素数は全体より小さくなります。一方、全単射があれば第18問から両者の要素数は一致するので矛盾します。Lean では、二つの型を数えるために `Fintype.ofFinite` で古典的選択を使って列挙データを取り出しました。
"
