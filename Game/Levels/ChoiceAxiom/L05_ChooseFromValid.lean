import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 5
Title "一般の選択：選んだ元が条件を満たす"

Introduction "
chooseFrom は Classical.choose によって存在命題から元を選ぶ非計算的な定義です。choose_spec はその性質の証明を返します。
"

/-- 一般の選択：選んだ元が条件を満たす。 -/
Statement {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  Hint (strict := true) "任意の添字について選択条件を示します。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "選んだ証人が集合に属するという性質を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Classical.choose_spec ({h} {i})`"
  exact Classical.choose_spec (h i)

NewDefinition TextII.chooseFrom
NewTheorem TextII.emptyFamilyChoice

Conclusion "
### 証明を振り返る
各集合の非空性から選んだ値は、その集合に属します。この所属を添字ごとに使うことで、選択関数の条件を検証できます。
"
