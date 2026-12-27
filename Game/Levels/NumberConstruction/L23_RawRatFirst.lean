import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 23
Title "分母 0 を許すときの (1, 1) と (0, 0)"

Introduction "
第18問の制限を外す実験です。分母が 0 でも交差積の式だけなら書けます。(1, 1) と (0, 0) を比べると何が起こりますか。

`TextII.rawRatRel` は整数の組をすべて受け付けます。(0, 0) に分数としての値は与えません。
"

/-- 分母 0 を許すときの (1, 1) と (0, 0)。 -/
Statement : TextII.rawRatRel (1, 1) (0, 0) := by
  Hint "(1, 1) を左に置き、交差積の式に二組の成分を入れます。"
  Hint (hidden := true) "入力例　`change (1 : ℤ) * 0 = 1 * 0`"
  change (1 : ℤ) * 0 = 1 * 0
  Hint "右の組の二成分がそれぞれ別の積に現れます。両方を計算しましょう。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.rawRatRel
NewTheorem TextII.halfEq

Conclusion "
### 証明を振り返る
左辺も右辺も 0 です。交差積という条件だけを見ると、(1, 1) は (0, 0) と関係を持ちます。
"
