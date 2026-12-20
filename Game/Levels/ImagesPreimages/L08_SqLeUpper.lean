import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 8
Title "符号を反転して右端を求める"

Introduction "
第7問の左端の結果だけで、右端の条件も引き出せますか。数直線を原点で折り返すと、入力の大小と二乗の値はそれぞれどう変わるでしょうか。
"

/-- 符号を反転して右端を求める。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  Hint (strict := true) "入力の符号を反転しても、平方に対する仮定 {h} はそのまま使えますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hneg : (-{x}) ^ 2 ≤ {r} ^ 2 := by nlinarith only [{h}]`"
  have hneg : (-x) ^ 2 ≤ r ^ 2 := by nlinarith only [h]
  Hint (strict := true) "符号を反転した入力に、第7問の左端の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have hl := TextII.sqLeLower (-{x}) {r} {hr} {hneg}`"
  have hl := TextII.sqLeLower (-x) r hr hneg
  Hint "両辺の符号を変えると不等号の向きはどうなりますか。"
  Hint (hidden := true) "入力例　`linarith only [{hl}]`"
  linarith only [hl]

NewTheorem TextII.sqLeLower

Conclusion "
### 証明を振り返る
x の代わりに −x を使っても二乗の値は変わりません。第7問の結論 −r ≤ −x を読み替えると x ≤ r です。第7問の背理法を通じて排中律を使っており、新たな場合分けは不要です。
"
