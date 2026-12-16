import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 19
Title "部分集合の包含写像は単射"

Introduction "集合 S を型として使用すると、元と所属証明を持つ部分型になります。"

/-- 部分集合の包含写像は単射。 -/
Statement {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  Hint "二つの元とその値の等号を導入します。"
  Hint (hidden := true) "入力例：`intro x y h`。変数名は画面に合わせてください。"
  intro x y h
  Hint "部分型の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "値の等号を用います。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewDefinition TextII.inclusion

Conclusion "包含写像は元を区別します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの元とその値の等号を導入します。 Lean：`intro x y h`\n2. 結論を導く定理の前提を新たな目標とする。 部分型の等号に帰着します。 Lean：`apply Subtype.ext`\n3. 得られた証明を現在の結論に適用する。 値の等号を用います。 Lean：`exact h`"
