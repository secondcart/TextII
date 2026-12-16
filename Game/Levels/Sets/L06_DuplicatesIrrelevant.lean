import Game.Topics.Sets

World "Sets"
Level 6
Title "外延性：重複しても同じ集合"

Introduction "
同じ要素が複数回記述されても集合は変わりません。前問で学んだ外延性と、同じ命題を二度選言しても意味が変わらないことを使います。
"

/-- 外延性：重複しても同じ集合。 -/
Statement : ({1, 1, 2, 3} : Set ℤ) = {1, 2, 3} := by
  Hint (strict := true) "同じ数を二度列挙した影響を、任意の整数が入る条件で調べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "列挙を選言に直すと、左側では 1 に等しいという条件が二度出てきます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint (strict := true) "同じ条件二つを隣り合うように括り直します。同じ命題の「または」は一つにまとめられます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [← or_assoc, or_self]`"
  simp only [← or_assoc, or_self]

NewTheorem or_assoc or_self

Conclusion "
### 証明を振り返る
1 を二度書いても、元が 1 に等しいかどうかという判定は一度で足ります。集合では同じ元の出現回数を数えないからです。
"
