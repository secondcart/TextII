import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 27
Title "有限集合は真部分集合と全単射にならない"

Introduction "
S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

全単射があると仮定すると要素数が等しくなり、真部分集合の狭義不等式と矛盾します。
"

/-- 有限集合は真部分集合と全単射にならない。 -/
Statement {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  Hint (strict := true) "全単射が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全単射 e を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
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
  Hint (strict := true) "真部分集合の狭義不等式を得ます。途中で使う `Fintype.card ↑{S} < Fintype.card {α}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hlt := TextII.subsetCardLt {S} {hS}`"
  have hlt := TextII.subsetCardLt S hS
  Hint (strict := true) "全単射による要素数の等号を得ます。途中で使う `Fintype.card {α} = Fintype.card ↑{S}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := Fintype.card_congr {e}`"
  have heq := Fintype.card_congr e
  Hint (strict := true) "狭義不等式と等号は矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.rangeFinite

Conclusion "
### 紙の証明
真部分集合 S には全体の少なくとも一つの元が欠ける。全体は有限なので S の要素数は全体より小さい。一方、全単射があれば両者の要素数は等しくなるから矛盾する。
"
