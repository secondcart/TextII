import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 58
Title "更新後の平方も 2 未満"

Introduction "
第57問で大きくなった値はまだ切断の中でしょうか。第56問で求めた差の符号を読みましょう。
"

/-- 更新後の平方も 2 未満。 -/
Statement (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  Hint (strict := true) "第56問から更新後の平方と 2 の差を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.sqrtStepSquare {q} {h}`"
  have he := TextII.sqrtStepSquare q h
  Hint (strict := true) "分子が負で分母が正なので、`div_neg_of_neg_of_pos` で商の符号を判定します。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 2 * ({q} ^ 2 - 2) / ({q} + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)`"
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  Hint "差が負であることを平方の上限に読み替えます。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.sqrtStepLarger div_neg_of_neg_of_pos

Conclusion "
### 証明を振り返る
q² − 2 が負なら更新後の平方から 2 を引いた値も負です。更新後も平方は 2 未満で、切断の中に残ります。
"
