import Game.Topics.SetFamilies

World "SetFamilies"
Level 1
Title "集合族：実数を添字とする一点集合"

Introduction "
集合族は添字 i に集合 A i を対応させる関数です。singletonFamily t は実数 t だけを含みます。添字と元の型は一般には異なります。
"

/-- 集合族：実数を添字とする一点集合。 -/
Statement : (2 : ℝ) ∈ TextII.singletonFamily 2 := by
  Hint (strict := true) "添字に 2 を入れると、対応する集合は実数 2 だけからなる一元集合です。"
  Hint (hidden := true) (strict := true) "入力例　`change (2 : ℝ) ∈ (\{2} : Set ℝ)`"
  change (2 : ℝ) ∈ ({2} : Set ℝ)
  Hint (strict := true) "一元集合に属するには、その唯一の元と等しければ十分です。今回はどちらも 2 です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_singleton_iff.mpr rfl`"
  exact Set.mem_singleton_iff.mpr rfl

NewDefinition TextII.singletonFamily

Conclusion "
### 証明を振り返る
添字 t のところに t だけを含む集合を対応させました。この族では 2 は添字としても元としても現れますが、一般の集合族では両者の型が違っても構いません。
"
