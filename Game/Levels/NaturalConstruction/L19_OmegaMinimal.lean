import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 19
Title "ω は任意の帰納的集合の部分集合"

Introduction "K は I の部分集合とは限りません。I と K の共通部分を候補として用いることが核心です。"

/-- ω は任意の帰納的集合の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  Hint "ω の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint (strict := true) "I と K の共通部分は I の部分集合です。"
  Hint (hidden := true) "入力例：`have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K`。変数名は画面に合わせてください。"
  have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K
  Hint (strict := true) "共通部分も帰納的です。"
  Hint (hidden := true) "入力例：`have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK`。変数名は画面に合わせてください。"
  have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK
  Hint (strict := true) "共通部分は ω を定める候補の一つです。"
  Hint (hidden := true) "入力例：`have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd`。変数名は画面に合わせてください。"
  have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd
  Hint "したがって x は K に属します。"
  Hint (hidden := true) "入力例：`exact h.2`。変数名は画面に合わせてください。"
  exact h.2

NewTheorem TextII.natInterSubset

Conclusion "ω は任意の帰納的集合の部分集合を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 ω の任意の元を取ります。 Lean：`intro x hx`\n2. 後で利用する中間結果を証明する。 I と K の共通部分は I の部分集合です。 Lean：`have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K`\n3. 後で利用する中間結果を証明する。 共通部分も帰納的です。 Lean：`have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK`\n4. 後で利用する中間結果を証明する。 共通部分は ω を定める候補の一つです。 Lean：`have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd`\n5. 得られた証明を現在の結論に適用する。 したがって x は K に属します。 Lean：`exact h.2`"
