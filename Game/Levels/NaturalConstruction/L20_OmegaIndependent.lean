import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 20
Title "ω は最初の帰納的集合の選び方に依存しない"

Introduction "ω は最初の帰納的集合の選び方に依存しない。仮定と証明目標を確認しましょう。"

/-- ω は最初の帰納的集合の選び方に依存しない。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  Hint "相互包含から集合の等号を示します。"
  apply Set.Subset.antisymm
  Hint "I から構成した ω の最小性を使います。"
  exact TextII.omegaSubsetAny z s I (TextII.omegaOf z s K) hI (TextII.omegaInductive z s K)
  Hint "K から構成した ω の最小性も使います。"
  exact TextII.omegaSubsetAny z s K (TextII.omegaOf z s I) hK (TextII.omegaInductive z s I)

NewTheorem TextII.omegaSubsetAny

Conclusion "ω は最初の帰納的集合の選び方に依存しないを証明できました。"
