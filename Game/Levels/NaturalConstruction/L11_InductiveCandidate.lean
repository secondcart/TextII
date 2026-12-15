import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 11
Title "出発点 I 自身も候補に含まれる"

Introduction "出発点 I 自身も候補に含まれる。仮定と証明目標を確認しましょう。"

/-- 出発点 I 自身も候補に含まれる。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  Hint "部分集合の条件と帰納性に分けます。"
  constructor
  Hint "I 自身への包含を示します。"
  intro x hx
  Hint "同じ集合への所属です。"
  exact hx
  Hint "I は帰納的と仮定されています。"
  exact hI

NewDefinition TextII.inductiveSubsets
NewTheorem TextII.firstThreeNotInductive

Conclusion "出発点 I 自身も候補に含まれるを証明できました。"
