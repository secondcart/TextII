import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 33
Title "商型から像への写像は全射"

Introduction "
第32問で異なる類は区別できました。今度は像のどの元にも届くかを確かめます。`y : Set.range f` のもつ `y.property` から、どんな入力を取り出せますか。
"

/-- 商型から像への写像は全射。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  Hint "像の任意の元 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "像への所属証明から元の入力を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {y}.property with ⟨a, ha⟩`"
  rcases y.property with ⟨a, ha⟩
  Hint "得られた入力から、商型の元をどのように作れますか。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.projection (TextII.fiberSetoid {f}) {a}, ?_⟩`"
  refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "像の所属から得た等号 {ha} を利用します。"
  Hint (hidden := true) "入力例　`exact {ha}`"
  exact ha

NewTheorem TextII.quotientToRangeInjective

Conclusion "
### 証明を振り返る
像の元はある f x と書けます。入力 x の同値類を取ればその元に写るので、像のすべての元が実現されます。
"
