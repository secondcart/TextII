import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 23
Title "三元集合の真部分集合に空集合が含まれる"

Introduction "三元集合の真部分集合に空集合が含まれる。仮定と証明目標を確認しましょう。"

/-- 三元集合の真部分集合に空集合が含まれる。 -/
Statement : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  Hint "真部分集合の条件を展開します。"
  change (∅ : Set (Fin 3)) ≠ Set.univ
  Hint "空集合が全体集合と等しいと仮定します。"
  intro h
  Hint "全体集合は0を含みます。"
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  Hint "等号で空集合への所属に書き換えます。"
  rw [← h] at hx
  Hint "空集合への所属は矛盾です。"
  exact hx

NewDefinition TextII.properThree
NewTheorem TextII.unitIntervalNotWellOrdered

Conclusion "三元集合の真部分集合に空集合が含まれるを証明できました。"
