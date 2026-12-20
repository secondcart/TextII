import Game.Topics.OrderRelations

World "OrderRelations"
Level 28
Title "二つの一点集合の下限"

Introduction "
第27問では下界の候補が一つに絞れました。それが下界であることと、どの下界もそれに含まれることを分けて確かめましょう。
"

/-- 二つの一点集合の下限。 -/
Statement : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  Hint "下界性と最大性に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "空集合は下界です。"
  Hint (hidden := true) "入力例　`exact (TextII.singletonLowerIff ∅).mpr rfl`"
  exact (TextII.singletonLowerIff ∅).mpr rfl
  Hint "任意の下界 L を取ります。"
  Hint (hidden := true) "入力例　`intro L hL`"
  intro L hL
  Hint (strict := true) "第27問の同値を使うと、任意の下界 {L} はどの集合に置き換えられますか。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {L} = ∅ := (TextII.singletonLowerIff {L}).mp {hL}`"
  have he : L = ∅ := (TextII.singletonLowerIff L).mp hL
  Hint "{L} を空集合に置き換えます。"
  Hint (hidden := true) "入力例　`subst {L}`"
  subst L
  Hint "空集合は自分自身に含まれます。"
  Hint (hidden := true) "入力例　`exact Set.empty_subset ∅`"
  exact Set.empty_subset ∅

NewTheorem TextII.singletonLowerIff

Conclusion "
### 証明を振り返る
二つの一点集合に共通する元はありません。下界が空集合ただ一つなら、それが下界の中で最大、すなわち下限です。

### 紙で考える課題

`Set ℕ` 全体を包含で順序付け、`TextII.singletons12 = {{1}, {2}}` の上界・上限・下界・下限を表にまとめてください。上界と下界は、候補をすべて表す条件で書きましょう。
"
