import Game.Topics.OrderRelations

World "OrderRelations"
Level 28
Title "確認問題：下限は空集合"

Introduction "
上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

下界は空集合しか存在しないので、その下限も空集合です。
"

/-- 確認問題：下限は空集合。 -/
Statement : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  Hint (strict := true) "下界性と最大性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "空集合は下界です。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.singletonLowerIff ∅).mpr rfl`"
  exact (TextII.singletonLowerIff ∅).mpr rfl
  Hint (strict := true) "任意の下界 L を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro L hL`"
  intro L hL
  Hint (strict := true) "下界は空集合に等しいです。途中で使う `{L} = ∅` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {L} = ∅ := (TextII.singletonLowerIff {L}).mp {hL}`"
  have he : L = ∅ := (TextII.singletonLowerIff L).mp hL
  Hint (strict := true) "{L} を空集合に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {L}`"
  subst L
  Hint (strict := true) "空集合は自分自身に含まれます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.empty_subset ∅`"
  exact Set.empty_subset ∅

NewTheorem TextII.singletonLowerIff

Conclusion "
### 証明を振り返る
二つの一点集合に共通する元はありません。下界が空集合ただ一つなら、それが下界の中で最大、すなわち下限です。
"
