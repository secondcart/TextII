import Game.Topics.Maps

World "Maps"
Level 10
Title "写像の外延性を使う"

Introduction "
同じ定義域・終域をもつ写像 f と g が、どの入力でも同じ値を返すとします。こうした各点での等式から写像の等号を示すのが、関数の外延性です。Lean では `funext x` で入力を一つ取ります。
"

/-- 写像の外延性を使う。 -/
Statement {α β : Type*} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  Hint "写像の外延性で、任意の入力に対する値の等号に変えましょう。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "仮定 {h} を入力 {x} に適用します。"
  Hint (hidden := true) "入力例　`exact {h} {x}`"
  exact h x

NewTactic funext

Conclusion "
### 証明を振り返る
任意の入力 x で f x = g x が成り立てば、二つの関数は等しいといえます。これが関数の外延性です。
"
