import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 25
Title "終域を像に変更した写像は全射"

Introduction "
第16回の `TextII.toRange f` は f の行き先を像に絞った写像です。像の元 y が持つ `y.property` を読むと、原像について何が分かりますか。
"

/-- 終域を像に変更した写像は全射。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  Hint "像の任意の元 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "像への所属条件から入力 a を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {y}.property with ⟨a, ha⟩`"
  rcases y.property with ⟨a, ha⟩
  Hint "取り出した等式から、どの入力が {y} に写ると分かりますか。"
  Hint (hidden := true) "入力例　`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "像の所属から得た等号を使います。"
  Hint (hidden := true) "入力例　`exact {ha}`"
  exact ha

NewTheorem TextII.finSubsetNumbering

Conclusion "
### 証明を振り返る
終域を像に絞ると、そこに属することの証明から原像を取り出せます。このため元の写像に全射性を仮定する必要はありません。
"
