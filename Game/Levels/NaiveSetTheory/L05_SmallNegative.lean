import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 5
Title "整数の例　−2 が残らない理由"

Introduction "
第4問の 2 の符号を変えます。−2 で成り立たなくなるのは、範囲の条件と追加の条件のどちらでしょうか。
"

/-- 整数の例　−2 が残らない理由。 -/
Statement : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  Hint "所属条件全体を括弧に入れ、その外に否定を置きます。"
  Hint (hidden := true) "入力例　`change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)`"
  change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)
  Hint "両端との比較に続いて、0 との比較を計算しましょう。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
−2 は −3 以上 3 以下です。しかし `0 ≤ -2` が偽なので、二条件を同時に満たすことはできません。
"
