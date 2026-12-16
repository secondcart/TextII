import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 4
Title "具体例：2は限定した集合に属する"

Introduction "
−3 以上 3 以下の整数から非負の元だけを取り出します。2 は元の集合に属し、さらに非負です。
"

/-- 具体例：2は限定した集合に属する。 -/
Statement : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  Hint (strict := true) "三つの不等式に展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2`"
  change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2
  Hint (strict := true) "具体的な数の大小関係を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.smallInts TextII.nonnegativeSmallInts

Conclusion "
### 証明を振り返る
2 は −3 以上 3 以下の整数で、かつ非負です。出発点の範囲と絞り込みの条件をともに満たしています。
"
