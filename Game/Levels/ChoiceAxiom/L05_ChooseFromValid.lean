import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 5
Title "一般の選択：選んだ元が条件を満たす"

Introduction "chooseFrom は Classical.choose によって存在命題から元を選ぶ非計算的な定義です。choose_spec はその性質の証明を返します。"

/-- 一般の選択：選んだ元が条件を満たす。 -/
Statement {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  Hint "任意の添字について選択条件を示します。"
  Hint (hidden := true) "入力例：`intro i`。変数名は画面に合わせてください。"
  intro i
  Hint "選んだ証人が集合に属するという性質を利用します。"
  Hint (hidden := true) "入力例：`exact Classical.choose_spec (h i)`。変数名は画面に合わせてください。"
  exact Classical.choose_spec (h i)

NewDefinition TextII.chooseFrom
NewTheorem TextII.emptyFamilyChoice

Conclusion "一般の選択：選んだ元が条件を満たすを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の添字について選択条件を示します。 Lean：`intro i`\n2. 得られた証明を現在の結論に適用する。 選んだ証人が集合に属するという性質を利用します。 Lean：`exact Classical.choose_spec (h i)`"
