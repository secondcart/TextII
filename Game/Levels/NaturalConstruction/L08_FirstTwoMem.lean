import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 8
Title "帰納的集合は1と2を含む"

Introduction "ここからは対象同士の所属 E と通常の Lean の部分集合への所属を区別します。I は Set U です。"

/-- 帰納的集合は1と2を含む。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  Hint (strict := true) "帰納的集合は0を含みます。"
  Hint (hidden := true) "入力例：`have h0 : z ∈ I := hI.1`。変数名は画面に合わせてください。"
  have h0 : z ∈ I := hI.1
  Hint (strict := true) "後者についての閉性を使います。"
  Hint (hidden := true) "入力例：`have h1 : s z ∈ I := hI.2 z h0`。変数名は画面に合わせてください。"
  have h1 : s z ∈ I := hI.2 z h0
  Hint (strict := true) "閉性をもう一度使います。"
  Hint (hidden := true) "入力例：`have h2 : s (s z) ∈ I := hI.2 (s z) h1`。変数名は画面に合わせてください。"
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  Hint "二つの結果をまとめます。"
  Hint (hidden := true) "入力例：`exact ⟨h1, h2⟩`。変数名は画面に合わせてください。"
  exact ⟨h1, h2⟩

NewDefinition TextII.IsInductiveSet
NewTheorem TextII.oneSubsetTwo

Conclusion "帰納的集合は1と2を含むを証明できました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 帰納的集合は0を含みます。 Lean：`have h0 : z ∈ I := hI.1`\n2. 後で利用する中間結果を証明する。 後者についての閉性を使います。 Lean：`have h1 : s z ∈ I := hI.2 z h0`\n3. 後で利用する中間結果を証明する。 閉性をもう一度使います。 Lean：`have h2 : s (s z) ∈ I := hI.2 (s z) h1`\n4. 得られた証明を現在の結論に適用する。 二つの結果をまとめます。 Lean：`exact ⟨h1, h2⟩`"
