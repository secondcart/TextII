import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 24
Title "分母 0 を許すときの (0, 0) と (2, 1)"

Introduction "
今度は (0, 0) を左に、(2, 1) を右に置きます。第23問と共通の組は二つの交差積にどう現れますか。
"

/-- 分母 0 を許すときの (0, 0) と (2, 1)。 -/
Statement : TextII.rawRatRel (0, 0) (2, 1) := by
  Hint "左の組の第一成分と第二成分を、それぞれどちらの積で使うか確認します。"
  Hint (hidden := true) "入力例　`change (0 : ℤ) * 1 = 0 * 2`"
  change (0 : ℤ) * 1 = 0 * 2
  Hint "右の組を変えても左の組には 0 が二つあります。積を計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.rawRatFirst

Conclusion "
### 証明を振り返る
0 × 1 = 0 × 2 です。第23問と合わせると、(1, 1) から (0, 0) を通って (2, 1) までつながります。
"
