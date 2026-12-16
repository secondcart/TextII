import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 17
Title "帰納的集合の共通部分も帰納的"

Introduction "帰納的集合の共通部分も帰納的。仮定と証明目標を確認しましょう。"

/-- 帰納的集合の共通部分も帰納的。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  Hint "帰納性の二条件に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "0 は両方の集合に属します。"
  Hint (hidden := true) "入力例：`exact ⟨hI.1, hK.1⟩`。変数名は画面に合わせてください。"
  exact ⟨hI.1, hK.1⟩
  Hint "共通部分の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "共通部分への所属を連言に直します。"
  Hint (hidden := true) "入力例：`change x ∈ I ∧ x ∈ K at hx`。変数名は画面に合わせてください。"
  change x ∈ I ∧ x ∈ K at hx
  Hint "両方の集合で後者についての閉性を使います。"
  Hint (hidden := true) "入力例：`exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩`。変数名は画面に合わせてください。"
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩

NewTheorem TextII.omegaSubsetI

Conclusion "帰納的集合の共通部分も帰納的を証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 帰納性の二条件に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 0 は両方の集合に属します。 Lean：`exact ⟨hI.1, hK.1⟩`\n3. 仮定を置くか、任意の対象を固定する。 共通部分の元を取ります。 Lean：`intro x hx`\n4. 定義上等しい具体的な式に読み替える。 共通部分への所属を連言に直します。 Lean：`change x ∈ I ∧ x ∈ K at hx`\n5. 得られた証明を現在の結論に適用する。 両方の集合で後者についての閉性を使います。 Lean：`exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩`"
