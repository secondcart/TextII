import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 19
Title "部分集合の包含写像は単射"

Introduction "
部分集合 S から全体へ戻すとき、違う二つの元が同じ値になるでしょうか。`TextII.inclusion S` は部分型の元から所属証明を外し、値だけを返します。
"

/-- 部分集合の包含写像は単射。 -/
Statement {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  Hint "二つの元とその値の等号を導入します。"
  Hint (hidden := true) "入力例　`intro x y h`"
  intro x y h
  Hint "部分型の二つの元が等しいことを、値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "目標は `↑{x} = ↑{y}` です。値の等号を用います。"
  Hint (hidden := true) "入力例　`exact {h}`"
  exact h

NewDefinition TextII.inclusion

Conclusion "
### 証明を振り返る
包含写像は各元の値を保ちます。写した後に値が等しければ、もとの部分集合の元としても等しいので単射です。
"
