import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 5
Title "具体例：−2は条件を満たさない"

Introduction "
まず調べる範囲 A があり、その中で条件 P を満たす元を集めます。元が入らない理由として、A の外にいる場合と P が偽の場合を区別しましょう。

式を整理して `¬((-3 ≤ -2 ∧ -2 ≤ 3) ∧ 0 ≤ -2)` という形で考えてみましょう。
"

/-- 具体例：−2は条件を満たさない。 -/
Statement : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  Hint (strict := true) "所属しないことを連言の否定として表します。"
  Hint (hidden := true) (strict := true) "入力例　`change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)`"
  change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)
  Hint (strict := true) "−2 は非負ではないので連言は偽です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
−2 はもとの範囲には入りますが、非負という追加条件を満たしません。どちらか一つの失敗で所属を否定できます。
"
