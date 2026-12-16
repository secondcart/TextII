import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 6
Title "冪集合の包含"

Introduction "
A ⊆ B なら A の部分集合は B の部分集合でもあります。集合を取る intro と元を取る intro を区別しましょう。
"

/-- 冪集合の包含。 -/
Statement {α : Type*} (A B : Set α) (hAB : A ⊆ B) : Set.powerset A ⊆ Set.powerset B := by
  Hint (strict := true) "冪集合の任意の元 S は集合です。"
  Hint (hidden := true) (strict := true) "入力例　`intro S hS`"
  intro S hS
  Hint (strict := true) "今度は {S} の任意の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{S} ⊆ {A} を使って {x} ∈ {A} を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hxA : {x} ∈ {A} := {hS} {hx}`"
  have hxA : x ∈ A := hS hx
  Hint (strict := true) "{A} ⊆ {B} を使って {x} ∈ {B} を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hAB} {hxA}`"
  exact hAB hxA

Conclusion "
### 証明を振り返る
A の部分集合を S とすると、S ⊆ A と A ⊆ B から S ⊆ B が従います。冪集合の包含はこの包含の推移性で説明できます。
"
