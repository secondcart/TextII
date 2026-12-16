import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 33
Title "商型上の有理数：1/2×2/1"

Introduction "
分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

代表元の同値関係に帰着します。
"

/-- 商型上の有理数：1/2×2/1。 -/
Statement : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  Hint (strict := true) "代表元の同値関係に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint (strict := true) "交差積を明示します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (2 : ℤ) * 1 = 2 * 1`"
  change (2 : ℤ) * 1 = 2 * 1
  Hint (strict := true) "具体的な数が入った式を計算して、両辺を比べます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.ratMul
NewTheorem TextII.ratAddHalf

Conclusion "
### 証明を振り返る
1/2 と 2/1 を掛けると 2/2 になります。交差積で 1/1 と同値だと確かめれば、商の中で積が 1 に等しいと分かります。
"
