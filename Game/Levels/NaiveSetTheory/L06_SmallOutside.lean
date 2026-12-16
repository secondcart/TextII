import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 6
Title "具体例：4は出発点の集合に属さない"

Introduction "
まず調べる範囲 A があり、その中で条件 P を満たす元を集めます。元が入らない理由として、A の外にいる場合と P が偽の場合を区別しましょう。

式を整理して `¬((-3 ≤ 4 ∧ 4 ≤ 3) ∧ 0 ≤ 4)` という形で考えてみましょう。
"

/-- 具体例：4は出発点の集合に属さない。 -/
Statement : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  Hint (strict := true) "非負であっても元の集合に属する必要があります。"
  Hint (hidden := true) (strict := true) "入力例　`change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)`"
  change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)
  Hint (strict := true) "4 ≤ 3 が偽であることを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
4 は非負でも、もとの集合の上端 3 を超えています。絞り込み条件だけでは元の範囲の外から要素を追加できません。
"
