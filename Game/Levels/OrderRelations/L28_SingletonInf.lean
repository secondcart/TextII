import Game.Topics.OrderRelations

World "OrderRelations"
Level 28
Title "確認問題：下限は空集合"

Introduction "下界は空集合しか存在しないので、その下限も空集合です。"

/-- 確認問題：下限は空集合。表示された命題を証明してください。 -/
Statement : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  Hint "下界性と最大性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "空集合は下界です。"
  Hint (hidden := true) "入力例：`exact (TextII.singletonLowerIff ∅).mpr rfl`。変数名は画面に合わせてください。"
  exact (TextII.singletonLowerIff ∅).mpr rfl
  Hint "任意の下界 L を取ります。"
  Hint (hidden := true) "入力例：`intro L hL`。変数名は画面に合わせてください。"
  intro L hL
  Hint (strict := true) "下界は空集合に等しいです。"
  Hint (hidden := true) "入力例：`have he : L = ∅ := (TextII.singletonLowerIff L).mp hL`。変数名は画面に合わせてください。"
  have he : L = ∅ := (TextII.singletonLowerIff L).mp hL
  Hint "L を空集合に置き換えます。"
  Hint (hidden := true) "入力例：`subst L`。変数名は画面に合わせてください。"
  subst L
  Hint "空集合は自分自身に含まれます。"
  Hint (hidden := true) "入力例：`exact Set.empty_subset ∅`。変数名は画面に合わせてください。"
  exact Set.empty_subset ∅

NewTheorem TextII.singletonLowerIff

Conclusion "台集合を教科書の冪集合に制限しても結果は同じです。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 下界性と最大性に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 空集合は下界です。 Lean：`exact (TextII.singletonLowerIff ∅).mpr rfl`\n3. 仮定を置くか、任意の対象を固定する。 任意の下界 L を取ります。 Lean：`intro L hL`\n4. 後で利用する中間結果を証明する。 下界は空集合に等しいです。 Lean：`have he : L = ∅ := (TextII.singletonLowerIff L).mp hL`\n5. 等しい対象を置き換える。 L を空集合に置き換えます。 Lean：`subst L`\n6. 得られた証明を現在の結論に適用する。 空集合は自分自身に含まれます。 Lean：`exact Set.empty_subset ∅`"
