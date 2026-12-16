import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 20
Title "ω は最初の帰納的集合の選び方に依存しない"

Introduction "ω は最初の帰納的集合の選び方に依存しない。仮定と証明目標を確認しましょう。"

/-- ω は最初の帰納的集合の選び方に依存しない。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  Hint "相互包含から集合の等号を示します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm
  Hint "I から構成した ω の最小性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.omegaSubsetAny z s I (TextII.omegaOf z s K) hI (TextII.omegaInductive z s K)`。変数名は画面に合わせてください。"
  exact TextII.omegaSubsetAny z s I (TextII.omegaOf z s K) hI (TextII.omegaInductive z s K)
  Hint "K から構成した ω の最小性も使います。"
  Hint (hidden := true) "入力例：`exact TextII.omegaSubsetAny z s K (TextII.omegaOf z s I) hK (TextII.omegaInductive z s I)`。変数名は画面に合わせてください。"
  exact TextII.omegaSubsetAny z s K (TextII.omegaOf z s I) hK (TextII.omegaInductive z s I)

NewTheorem TextII.omegaSubsetAny

Conclusion "ω は最初の帰納的集合の選び方に依存しないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 相互包含から集合の等号を示します。 Lean：`apply Set.Subset.antisymm`\n2. 得られた証明を現在の結論に適用する。 I から構成した ω の最小性を使います。 Lean：`exact TextII.omegaSubsetAny z s I (TextII.omegaOf z s K) hI (TextII.omegaInductive z s K)`\n3. 得られた証明を現在の結論に適用する。 K から構成した ω の最小性も使います。 Lean：`exact TextII.omegaSubsetAny z s K (TextII.omegaOf z s I) hK (TextII.omegaInductive z s I)`"
