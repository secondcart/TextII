import Game.Topics.Maps

World "Maps"
Level 10
Title "写像の外延性を使う"

Introduction "
集合の外延性は所属条件を比較します。写像の外延性 funext は、同じ定義域・終域を持つ写像について各入力の値を比較します。
"

/-- 写像の外延性を使う。 -/
Statement {α β : Type*} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  Hint (strict := true) "funext x で任意の入力 x における値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`funext x`"
  funext x
  Hint (strict := true) "仮定 {h} を入力 {x} に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {x}`"
  exact h x

NewTactic funext

Conclusion "
### 証明を振り返る
任意の入力 x で f x = g x が成り立てば、二つの関数は等しいといえます。これが関数の外延性です。
"
