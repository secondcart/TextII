import Game.Topics.SetOperations

World "SetOperations"
Level 7
Title "元の集合は和集合の部分集合"

Introduction "
前問と対になる包含です。和集合には A の元がすべて含まれます。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。
"

/-- 元の集合は和集合の部分集合。 -/
Statement {α : Type*} (A B : Set α) : A ⊆ A ∪ B := by
  Hint (strict := true) "A の任意の元を一つ取り、和集合へ移せることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "和集合に入るには A か B のどちらかでよいので、A の側を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "元を選んだときに得た A への所属がそのまま使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 証明を振り返る
A の元は必ず和集合に残ります。B にしか属さない元があれば和集合の方が真に大きくなり、B ⊆ A なら和集合は A と一致します。
"
