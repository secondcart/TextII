import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 35
Title "可算集合の像は可算"

Introduction "
定義域が可算でも、写像 f が終域のすべての元に届くとは限りません。第13回で学んだ終域の取り替えを使うと、どこへの全射が作れますか。
"

/-- 可算集合の像は可算。 -/
Statement {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  Hint "終域を像に制限した全射を再利用します。"
  Hint (hidden := true) "入力例　`exact Function.Surjective.countable (TextII.toRangeSurjective {f})`"
  exact Function.Surjective.countable (TextII.toRangeSurjective f)

NewTheorem Function.Surjective.countable TextII.countableFromEnumeration

Conclusion "
### 紙の証明
終域を `Set.range f` に限ると、そのどの元にも定義域の元が対応します。よって `TextII.toRangeSurjective f` が与える全射と定義域の可算性から、像は可算です。元の終域の大きさは問いません。
"
