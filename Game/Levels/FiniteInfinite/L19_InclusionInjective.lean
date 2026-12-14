import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 19
Title "部分集合の包含写像は単射"

Introduction "集合 S を型として使用すると、元と所属証明を持つ部分型になります。"

/-- 部分集合の包含写像は単射。 -/
Statement {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  Hint "二つの元とその値の等号を導入します。"
  intro x y h
  Hint "部分型の等号に帰着します。"
  apply Subtype.ext
  Hint "値の等号を用います。"
  exact h

NewDefinition TextII.inclusion

Conclusion "包含写像は元を区別します。"
