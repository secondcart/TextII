import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 12
Title "共通部分 ω への所属条件"

Introduction "
帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ω は I の帰納的部分集合全体の共通部分です。I が帰納的なら候補は非空です。
"

/-- 共通部分 ω への所属条件。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  Hint (strict := true) "所属条件を両方向に証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "共通部分の元と帰納的部分集合 J を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx J hJI hJ`"
  intro hx J hJI hJ
  Hint (strict := true) "共通部分は各候補の部分集合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_sInter.mp {hx} {J} ⟨{hJI}, {hJ}⟩`"
  exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩
  Hint (strict := true) "逆に全候補への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "集合族の共通部分への所属条件を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.mem_sInter.mpr`"
  apply Set.mem_sInter.mpr
  Hint (strict := true) "任意の候補 J を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro J hJ`"
  intro J hJ
  Hint (strict := true) "目標は `{x} ∈ {J}` です。候補の二条件を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx} {J} {hJ}.1 {hJ}.2`"
  exact hx J hJ.1 hJ.2

NewDefinition TextII.omegaOf
NewTheorem TextII.inductiveCandidate Set.mem_sInter

Conclusion "
### 証明を振り返る
ω は I の帰納的部分集合すべての共通部分です。x がそこに入るには、どの候補 J を選んでも x ∈ J となることが必要十分です。
"
