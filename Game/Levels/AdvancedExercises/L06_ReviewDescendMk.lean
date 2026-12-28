import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 6
Title "商型の代表元に対する計算規則"

Introduction "
同値な入力を一つにまとめたとき、代表元 `a` の類で写像の値はどう計算できるでしょうか。

第16回の `TextII.projection s` は元をその同値類に送り、`TextII.descend s f h` は類に値を割り当てます。`h` はその値が代表元によらないことを保証します。今回は第16回第13問の計算規則を定義から確かめます。
"

/-- 商型の代表元に対する計算規則。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  Hint "`Quotient.lift` に代表元の類を渡すと、両辺は定義上どんな式になりますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.productMapUnitSurj
DisabledTheorem TextII.descendOnRep

Conclusion "
### 証明を振り返る
`a` の類での値は `f a` です。この計算規則のおかげで、商型の元を代表元で表せば、元の写像についての等式に戻れます。
"
