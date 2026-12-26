import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 1
Title "冪集合への所属条件"

Introduction "
`A = {1, 2}` のとき、`{1}` は `A` の冪集合に入りますか。どの集合の元を調べればよいでしょうか。

`Set α` は型 `α` の元から作る部分集合すべての型です。`A : Set α` を一つ指定すると、その部分集合全体が `Set.powerset A`、画面での `𝒫 A` です。
"

/-- 冪集合への所属条件。 -/
Statement {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  Hint "`𝒫` の定義に戻って、左辺が右辺と同じ条件になるか確かめましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
`B ∈ 𝒫 A` を一段ほどくと `B ⊆ A` になります。例えば `{1}` の唯一の元 1 は `{1, 2}` に入るので、`{1}` はこの集合の冪集合の元です。
"
