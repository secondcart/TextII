import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 19
Title "部分集合の包含写像は単射"

Introduction "
S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

集合 S を型として使用すると、元と所属証明を持つ部分型になります。
"

/-- 部分集合の包含写像は単射。 -/
Statement {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  Hint (strict := true) "二つの元とその値の等号を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y h`"
  intro x y h
  Hint (strict := true) "部分型の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "目標は `↑{x} = ↑{y}` です。値の等号を用います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewDefinition TextII.inclusion

Conclusion "
### 証明を振り返る
包含写像は各元の値を保ちます。写した後に値が等しければ、もとの部分集合の元としても等しいので単射です。
"
