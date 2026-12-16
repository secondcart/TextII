import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 16
Title "ω は出発点 I の部分集合"

Introduction "ω は出発点 I の部分集合。仮定と証明目標を確認しましょう。"

/-- ω は出発点 I の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  Hint "ω の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "I 自身が候補に含まれることを使います。"
  Hint (hidden := true) "入力例：`exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)`。変数名は画面に合わせてください。"
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)

NewTheorem TextII.omegaInductive

Conclusion "ω は出発点 I の部分集合を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 ω の任意の元を取ります。 Lean：`intro x hx`\n2. 得られた証明を現在の結論に適用する。 I 自身が候補に含まれることを使います。 Lean：`exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)`"
