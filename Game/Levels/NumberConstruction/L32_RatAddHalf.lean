import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 32
Title "商型上の加法で 1/2 + 1/2 を計算する"

Introduction "
第28問を使って商型上の加法が定まりました。1/2 と 1/2 を足すとき、`TextII.ratAddPair` が作る分子と分母は何ですか。
"

/-- 商型上の加法で 1/2 + 1/2 を計算する。 -/
Statement : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  Hint "`Quotient.sound` を使い、通分の結果を 1/1 の代表元と比べます。"
  Hint (hidden := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint "通分後の組を約分せずに、1/1 との交差積を式にしましょう。"
  Hint (hidden := true) "入力例　`change (4 : ℤ) * 1 = 4 * 1`"
  change (4 : ℤ) * 1 = 4 * 1
  Hint "交差積の両辺を整数として計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.ratAdd
NewTheorem TextII.ratMulRespect

Conclusion "
### 証明を振り返る
通分すると分子は 1 × 2 + 2 × 1 = 4、分母は 2 × 2 = 4 です。4/4 と 1/1 の交差積が等しいので、和は 1 です。
"
