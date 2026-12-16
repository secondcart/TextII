import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 25
Title "終域を像に変更した写像は全射"

Introduction "
第16回の TextII.toRange を再利用します。元の写像 f 自体が全射である必要はありません。
"

/-- 終域を像に変更した写像は全射。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  Hint (strict := true) "像の任意の元 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "像への所属条件から入力 a を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {y}.property with ⟨a, ha⟩`"
  rcases y.property with ⟨a, ha⟩
  Hint (strict := true) "証人として {a} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint (strict := true) "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "像の所属から得た等号を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha

NewTheorem TextII.finSubsetNumbering

Conclusion "
### 証明を振り返る
終域を像に絞ると、そこに属することの証明から原像を取り出せます。このため元の写像に全射性を仮定する必要はありません。
"
