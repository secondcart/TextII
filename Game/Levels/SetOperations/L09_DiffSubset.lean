import Game.Topics.SetOperations

World "SetOperations"
Level 9
Title "差集合は元の集合の部分集合"

Introduction "
B に属さない条件を取り出しても、今回の目標には使う必要がありません。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。
"

/-- 差集合は元の集合の部分集合。 -/
Statement {α : Type*} (A B : Set α) : A \ B ⊆ A := by
  Hint (strict := true) "差集合に残った元を一つ取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "仮定には A への所属と B への非所属が含まれています。二つに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with ⟨ha, hnb⟩`"
  rcases hx with ⟨ha, hnb⟩
  Hint (strict := true) "A に入ることだけが目標です。取り出した第一条件で十分です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha

Conclusion "
### 証明を振り返る
差集合を作るとき、A にあった元の一部は除かれますが、新しい元は加わりません。そこで差集合は常に A に含まれます。
"
