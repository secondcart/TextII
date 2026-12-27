import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 33
Title "商型上の乗法で 1/2 × 2/1 を計算する"

Introduction "
第32問の和に続き、今度は 1/2 に 2/1 を掛けます。計算で得られる組は第32問の組と同じでしょうか。類はどうでしょうか。
"

/-- 商型上の乗法で 1/2 × 2/1 を計算する。 -/
Statement : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  Hint "第31問で代表元によらないと分かった積について、`Quotient.sound` で代表元どうしを比べます。"
  Hint (hidden := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint "分子どうしと分母どうしを掛けた結果を、1/1 との交差積に入れます。"
  Hint (hidden := true) "入力例　`change (2 : ℤ) * 1 = 2 * 1`"
  change (2 : ℤ) * 1 = 2 * 1
  Hint "左右の積が一致することを計算で確かめます。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.ratMul
NewTheorem TextII.ratAddHalf

Conclusion "
### 証明を振り返る
積の代表元は (2, 2) で、第32問の (4, 4) と異なります。それでも両方が (1, 1) と同じ類なので、どちらの答えも 1 です。
"
