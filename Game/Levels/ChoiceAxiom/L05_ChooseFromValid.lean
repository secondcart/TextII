import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 5
Title "一般の選択で得た値の所属"

Introduction "
第3問の障害が一つもなく、すべての `A i` が非空なら、どこから選んだ値の所属証明を得られるでしょうか。

`TextII.chooseFrom A h i` は `Classical.choose (h i)` と定義しました。`h i` は、条件を満たす元が存在するという証明です。
"

/-- 一般の選択で得た値の所属。 -/
Statement {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  Hint "どの集合での所属を示すのか、添字を固定します。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "`{h} {i}` が保証する存在に対して、選んだ元が満たす性質を取り出しましょう。"
  Hint (hidden := true) "入力例　`exact Classical.choose_spec ({h} {i})`"
  exact Classical.choose_spec (h i)

NewDefinition TextII.chooseFrom
NewTheorem TextII.chooseFromValid
DisabledTheorem TextII.chooseFromValid

Conclusion "
### 証明を振り返る
`Classical.choose` が選ぶ元と、`Classical.choose_spec` が与えるその元の性質は対になっています。ここでの性質は、指定した `A i` への所属です。
"
