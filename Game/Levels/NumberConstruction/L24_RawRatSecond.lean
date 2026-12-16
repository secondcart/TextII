import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 24
Title "反例の準備：第二の関係"

Introduction "
分母の制限を取り払って、組 (0,0) を間に置きます。両端を直接比較したときと、この組を介して比較したときの違いを調べます。

式を整理して `0 * 1 = 0 * 2` という形で考えてみましょう。
"

/-- 反例の準備：第二の関係。 -/
Statement : TextII.rawRatRel (0, 0) (2, 1) := by
  Hint (strict := true) "交差積を計算します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (0 : ℤ) * 1 = 0 * 2`"
  change (0 : ℤ) * 1 = 0 * 2
  Hint (strict := true) "両辺は0です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.rawRatFirst

Conclusion "
### 証明を振り返る
(0, 0) と (2, 1) でも交差積はともに 0 です。これで 1 と 2 を表す異なる分数が同じ中間の組を介して結ばれてしまいます。
"
