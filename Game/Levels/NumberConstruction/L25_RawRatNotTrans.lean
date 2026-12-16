import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 25
Title "分母零を許すと推移性が壊れる"

Introduction "
分母の制限を取り払って、組 (0,0) を間に置きます。両端を直接比較したときと、この組を介して比較したときの違いを調べます。

途中で `TextII.rawRatRel (1, 1) (2, 1)` が分かると、どの条件に使えるでしょうか。
"

/-- 分母零を許すと推移性が壊れる。 -/
Statement : ¬ TextII.RelTrans TextII.rawRatRel := by
  Hint (strict := true) "推移性を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの関係から第三の関係が従うはずです。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {h} (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond`"
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  Hint (strict := true) "しかし交差積は異なります。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (1 : ℤ) * 1 = 1 * 2 at {he}`"
  change (1 : ℤ) * 1 = 1 * 2 at he
  Hint (strict := true) "数値の矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {he}`"
  norm_num at he

NewTheorem TextII.rawRatSecond

Conclusion "
### 紙の証明
(1,1) と (0,0)、(0,0) と (2,1) はいずれも交差積が両側とも 0 で等しい。ところが両端の組では 1×1 と 1×2 が異なる。したがって分母に 0 を許した関係は推移的でない。
"
