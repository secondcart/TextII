import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 12
Title "共通部分 ω への所属条件"

Introduction "ω は I の帰納的部分集合全体の共通部分です。I が帰納的なら候補は非空です。"

/-- 共通部分 ω への所属条件。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  Hint "所属条件を両方向に証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "共通部分の元と帰納的部分集合 J を取ります。"
  Hint (hidden := true) "入力例：`intro hx J hJI hJ`。変数名は画面に合わせてください。"
  intro hx J hJI hJ
  Hint "共通部分は各候補の部分集合です。"
  Hint (hidden := true) "入力例：`exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩`。変数名は画面に合わせてください。"
  exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩
  Hint "逆に全候補への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "集合族の共通部分への所属条件を使います。"
  Hint (hidden := true) "入力例：`apply Set.mem_sInter.mpr`。変数名は画面に合わせてください。"
  apply Set.mem_sInter.mpr
  Hint "任意の候補 J を取ります。"
  Hint (hidden := true) "入力例：`intro J hJ`。変数名は画面に合わせてください。"
  intro J hJ
  Hint "候補の二条件を使います。"
  Hint (hidden := true) "入力例：`exact hx J hJ.1 hJ.2`。変数名は画面に合わせてください。"
  exact hx J hJ.1 hJ.2

NewDefinition TextII.omegaOf
NewTheorem TextII.inductiveCandidate Set.mem_sInter

Conclusion "共通部分 ω への所属条件を証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 所属条件を両方向に証明します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 共通部分の元と帰納的部分集合 J を取ります。 Lean：`intro hx J hJI hJ`\n3. 得られた証明を現在の結論に適用する。 共通部分は各候補の部分集合です。 Lean：`exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩`\n4. 仮定を置くか、任意の対象を固定する。 逆に全候補への所属を仮定します。 Lean：`intro hx`\n5. 結論を導く定理の前提を新たな目標とする。 集合族の共通部分への所属条件を使います。 Lean：`apply Set.mem_sInter.mpr`\n6. 仮定を置くか、任意の対象を固定する。 任意の候補 J を取ります。 Lean：`intro J hJ`\n7. 得られた証明を現在の結論に適用する。 候補の二条件を使います。 Lean：`exact hx J hJ.1 hJ.2`"
