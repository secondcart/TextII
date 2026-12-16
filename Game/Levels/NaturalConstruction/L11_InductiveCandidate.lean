import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 11
Title "出発点 I 自身も候補に含まれる"

Introduction "出発点 I 自身も候補に含まれる。仮定と証明目標を確認しましょう。"

/-- 出発点 I 自身も候補に含まれる。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  Hint "部分集合の条件と帰納性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "I 自身への包含を示します。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "同じ集合への所属です。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx
  Hint "I は帰納的と仮定されています。"
  Hint (hidden := true) "入力例：`exact hI`。変数名は画面に合わせてください。"
  exact hI

NewDefinition TextII.inductiveSubsets
NewTheorem TextII.firstThreeNotInductive

Conclusion "出発点 I 自身も候補に含まれるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 部分集合の条件と帰納性に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 I 自身への包含を示します。 Lean：`intro x hx`\n3. 得られた証明を現在の結論に適用する。 同じ集合への所属です。 Lean：`exact hx`\n4. 得られた証明を現在の結論に適用する。 I は帰納的と仮定されています。 Lean：`exact hI`"
