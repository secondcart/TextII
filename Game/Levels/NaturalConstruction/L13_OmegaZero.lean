import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 13
Title "ω は0を含む"

Introduction "ω は0を含む。仮定と証明目標を確認しましょう。"

/-- ω は0を含む。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  Hint "全候補への所属を示します。"
  Hint (hidden := true) "入力例：`apply (TextII.memOmega z s I z).mpr`。変数名は画面に合わせてください。"
  apply (TextII.memOmega z s I z).mpr
  Hint "任意の帰納的部分集合を取ります。"
  Hint (hidden := true) "入力例：`intro J hJI hJ`。変数名は画面に合わせてください。"
  intro J hJI hJ
  Hint "すべての帰納的集合は0を含みます。"
  Hint (hidden := true) "入力例：`exact hJ.1`。変数名は画面に合わせてください。"
  exact hJ.1

NewTheorem TextII.memOmega

Conclusion "ω は0を含むを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 全候補への所属を示します。 Lean：`apply (TextII.memOmega z s I z).mpr`\n2. 仮定を置くか、任意の対象を固定する。 任意の帰納的部分集合を取ります。 Lean：`intro J hJI hJ`\n3. 得られた証明を現在の結論に適用する。 すべての帰納的集合は0を含みます。 Lean：`exact hJ.1`"
