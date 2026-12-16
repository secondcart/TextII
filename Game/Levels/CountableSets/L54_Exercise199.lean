import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 54
Title "可算和による有理数の可算性"

Introduction "
正の分母を一つ固定すると、分子は整数を順に並べれば尽くせます。分母の番号と分子の番号を合わせれば有理数全体を扱えます。

途中で `(⋃ i, TextII.denominatorRow i).Countable` が分かると、どの条件に使えるでしょうか。
"

/-- 可算和による有理数の可算性。 -/
Statement : Countable ℚ := by
  Hint (strict := true) "正の分母を添字とする可算和を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable`"
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  Hint (strict := true) "和集合を全体集合に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.denominatorUnion] at {h}`"
  rw [TextII.denominatorUnion] at h
  Hint (strict := true) "全体集合の可算性から型の可算性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.countable_univ_iff.mp {h}`"
  exact Set.countable_univ_iff.mp h

NewTheorem Set.countable_univ_iff TextII.denominatorUnion

Conclusion "
### 紙の証明
正の分母は可算個しかなく、分母を一つ固定した行も可算である。可算個の可算集合の和は可算だから、これらの行を合わせて得られる有理数全体は可算である。
"
