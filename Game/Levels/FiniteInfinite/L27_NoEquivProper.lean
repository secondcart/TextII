import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 27
Title "命題17.6：有限集合は真部分集合と全単射にならない"

Introduction "全単射があると仮定すると要素数が等しくなり、真部分集合の狭義不等式と矛盾します。"

/-- 命題17.6：有限集合は真部分集合と全単射にならない。 -/
Statement {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  Hint "全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "全単射 e を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "α の列挙データを局所的に構成します。"
  Hint (hidden := true) "入力例：`letI : Fintype α := Fintype.ofFinite α`。変数名は画面に合わせてください。"
  letI : Fintype α := Fintype.ofFinite α
  Hint "S の有限性を登録します。"
  Hint (hidden := true) "入力例：`letI : Finite S := TextII.subsetFinite S`。変数名は画面に合わせてください。"
  letI : Finite S := TextII.subsetFinite S
  Hint "S の列挙データを構成します。"
  Hint (hidden := true) "入力例：`letI : Fintype S := Fintype.ofFinite S`。変数名は画面に合わせてください。"
  letI : Fintype S := Fintype.ofFinite S
  Hint (strict := true) "真部分集合の狭義不等式を得ます。"
  Hint (hidden := true) "入力例：`have hlt := TextII.subsetCardLt S hS`。変数名は画面に合わせてください。"
  have hlt := TextII.subsetCardLt S hS
  Hint (strict := true) "全単射による要素数の等号を得ます。"
  Hint (hidden := true) "入力例：`have heq := Fintype.card_congr e`。変数名は画面に合わせてください。"
  have heq := Fintype.card_congr e
  Hint "狭義不等式と等号は矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.rangeFinite

Conclusion "有限集合と真部分集合は同じ大きさになりません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全単射が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 全単射 e を取り出します。 Lean：`rcases h with ⟨e⟩`\n3. 現在のゴールに対応する証明操作を行う。 α の列挙データを局所的に構成します。 Lean：`letI : Fintype α := Fintype.ofFinite α`\n4. 現在のゴールに対応する証明操作を行う。 S の有限性を登録します。 Lean：`letI : Finite S := TextII.subsetFinite S`\n5. 現在のゴールに対応する証明操作を行う。 S の列挙データを構成します。 Lean：`letI : Fintype S := Fintype.ofFinite S`\n6. 後で利用する中間結果を証明する。 真部分集合の狭義不等式を得ます。 Lean：`have hlt := TextII.subsetCardLt S hS`\n7. 後で利用する中間結果を証明する。 全単射による要素数の等号を得ます。 Lean：`have heq := Fintype.card_congr e`\n8. 整数・自然数の線形算術を確認する。 狭義不等式と等号は矛盾します。 Lean：`omega`"
