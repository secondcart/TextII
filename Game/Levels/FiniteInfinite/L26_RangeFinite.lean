import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 26
Title "有限集合の像は有限"

Introduction "
有限個の入力を無限の集合へ送っても、像は有限でしょうか。第25問の全射の定義域と終域に注目して、第20問で使った単射の場合と比べます。
"

/-- 有限集合の像は有限。 -/
Statement {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  Hint "像への全射を使い、有限性を移します。"
  Hint (hidden := true) "入力例　`exact Finite.of_surjective (TextII.toRange {f}) (TextII.toRangeSurjective {f})`"
  exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)

NewTheorem TextII.toRangeSurjective Finite.of_surjective

Conclusion "
### 紙の証明
定義域の有限個の元をすべて並べ、それぞれに f を作用させます。像のどの元にも原像があるので、この有限のリストで像を尽くせます。異なる入力が同じ値を取る場合は、重複を除けば済みます。
"
