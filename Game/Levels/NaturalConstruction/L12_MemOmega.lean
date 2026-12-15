import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 12
Title "共通部分 ω への所属条件"

Introduction "ω は I の帰納的部分集合全体の共通部分です。I が帰納的なら候補は非空です。"

/-- 共通部分 ω への所属条件。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  Hint "所属条件を両方向に証明します。"
  constructor
  Hint "共通部分の元と帰納的部分集合 J を取ります。"
  intro hx J hJI hJ
  Hint "共通部分は各候補の部分集合です。"
  exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩
  Hint "逆に全候補への所属を仮定します。"
  intro hx
  Hint "集合族の共通部分への所属条件を使います。"
  apply Set.mem_sInter.mpr
  Hint "任意の候補 J を取ります。"
  intro J hJ
  Hint "候補の二条件を使います。"
  exact hx J hJ.1 hJ.2

NewDefinition TextII.omegaOf
NewTheorem TextII.inductiveCandidate Set.mem_sInter

Conclusion "共通部分 ω への所属条件を証明できました。"
