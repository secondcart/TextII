import Game.Topics.Sets

World "Sets"
Level 6
Title "外延性：重複しても同じ集合"

Introduction "
第5問では、元を書く順番を変えても同じ集合になりました。同じ元を二度書いた場合はどうでしょうか。外延性を使い、所属条件に現れる選言を比べます。
"

/-- 外延性：重複しても同じ集合。 -/
Statement : ({1, 1, 2, 3} : Set ℤ) = {1, 2, 3} := by
  Hint "同じ数を二度列挙した影響を、任意の整数が入る条件で調べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "列挙を選言に直すと、左側では 1 に等しいという条件が二度出てきます。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "同じ条件二つを隣り合うように括り直します。同じ命題の「または」は一つにまとめられます。"
  Hint (hidden := true) "入力例　`simp only [← or_assoc, or_self]`"
  simp only [← or_assoc, or_self]

NewTheorem or_assoc or_self

Conclusion "
### 証明を振り返る
1 を二度書いても、元が 1 に等しいかどうかという判定は一度で足ります。集合では同じ元の出現回数を数えないからです。
"
