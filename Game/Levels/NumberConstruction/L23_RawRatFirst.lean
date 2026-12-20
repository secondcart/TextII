import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 23
Title "分母が 0 の組を介する関係 (1, 1) から (0, 0) へ"

Introduction "
分母の制限を取り払って、組 (0,0) を間に置きます。両端を直接比較したときと、この組を介して比較したときの違いを調べます。

式を整理して `1 * 0 = 1 * 0` という形で考えてみましょう。
"

/-- 分母が 0 の組を介する関係 (1, 1) から (0, 0) へ。 -/
Statement : TextII.rawRatRel (1, 1) (0, 0) := by
  Hint "交差積を計算します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) "入力例　`change (1 : ℤ) * 0 = 1 * 0`"
  change (1 : ℤ) * 0 = 1 * 0
  Hint "両辺は0です。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.rawRatRel
NewTheorem TextII.halfEq

Conclusion "
### 証明を振り返る
分母 0 を許してしまうと、(1, 1) と (0, 0) の交差積は両側とも 0 です。交差積だけではこの異常な組を排除できません。
"
