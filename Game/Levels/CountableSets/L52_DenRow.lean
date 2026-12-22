import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 52
Title "分母固定の集合は可算"

Introduction "
今度は表の行を正の分母 q で指定します。分子を整数全体で動かしてできる行を、どの写像の値域と見れば第35問を使えるでしょうか。
"

/-- 分母固定の集合は可算。 -/
Statement (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  Hint "分母を固定し、分子だけを動かす写像の値域を表示しましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.denominatorRow`"
  unfold TextII.denominatorRow
  Hint "第35問の定理を使いましょう。どの写像に適用するかは、今のゴールから決まります。"
  Hint (hidden := true) "入力例　`apply TextII.countableRange`"
  apply TextII.countableRange

NewDefinition TextII.denominatorRow
NewTheorem TextII.block3CountablyInfinite

Conclusion "
### 紙の証明
分母を q に固定すると、行の集合は整数 p に分数 p/q を対応させる写像の像です。整数は可算なので、その像も可算です。規約として、ここでは約分前の表示も許します。
"
