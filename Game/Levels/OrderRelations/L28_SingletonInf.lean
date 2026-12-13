import Game.Topics.OrderRelations

World "OrderRelations"
Level 28
Title "確認問題：下限は空集合"

Introduction "下界は空集合しか存在しないので、その下限も空集合です。"

/-- 確認問題：下限は空集合。表示された命題を証明してください。 -/
Statement : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  Hint "下界性と最大性に分けます。"
  constructor
  Hint "空集合は下界です。"
  exact (TextII.singletonLowerIff ∅).mpr rfl
  Hint "任意の下界 L を取ります。"
  intro L hL
  Hint "下界は空集合に等しいです。"
  have he : L = ∅ := (TextII.singletonLowerIff L).mp hL
  Hint "L を空集合に置き換えます。"
  subst L
  Hint "空集合は自分自身に含まれます。"
  exact Set.empty_subset ∅

NewTheorem TextII.singletonLowerIff

Conclusion "台集合を教科書の冪集合に制限しても結果は同じです。"
