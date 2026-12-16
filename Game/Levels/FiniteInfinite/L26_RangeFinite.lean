import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 26
Title "有限集合の像は有限"

Introduction "
S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

終域 β は無限でも構いません。
"

/-- 有限集合の像は有限。 -/
Statement {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  Hint (strict := true) "像への全射を使い、有限性を移します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Finite.of_surjective (TextII.toRange {f}) (TextII.toRangeSurjective {f})`"
  exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)

NewTheorem TextII.toRangeSurjective Finite.of_surjective

Conclusion "
### 紙の証明
定義域の有限個の元をすべて並べ、各元に f を作用させる。像の元には必ず原像があるから、この有限のリストで像を尽くせる。異なる入力が同じ値を取っても結論は変わらない。
"
