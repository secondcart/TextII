import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 35
Title "可算集合の像は可算"

Introduction "
同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

ここで示すのは `(range f).Countable` です。
"

/-- 可算集合の像は可算。 -/
Statement {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  Hint (strict := true) "終域を像に制限した全射を再利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Function.Surjective.countable (TextII.toRangeSurjective {f})`"
  exact Function.Surjective.countable (TextII.toRangeSurjective f)

NewTheorem Function.Surjective.countable TextII.countableFromEnumeration

Conclusion "
### 紙の証明
定義域の元を自然数で区別し、像の各元には、それを出力する入力に付いた番号のうち最小のものを割り当てる。番号が一致すれば入力も出力も等しい。したがって像は可算である。
"
