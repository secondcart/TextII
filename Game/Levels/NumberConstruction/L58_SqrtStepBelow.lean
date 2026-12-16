import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 58
Title "更新式の平方も2未満"

Introduction "
平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `TextII.sqrtStep q ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2` が分かると、どの条件に使えるでしょうか。
"

/-- 更新式の平方も2未満。 -/
Statement (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  Hint (strict := true) "平方の差の等式です。途中で使う `TextII.sqrtStep {q} ^ 2 - 2 = 2 * ({q} ^ 2 - 2) / ({q} + 2) ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.sqrtStepSquare {q} {h}`"
  have he := TextII.sqrtStepSquare q h
  Hint (strict := true) "分子は負、分母は正です。途中で使う `2 * ({q} ^ 2 - 2) / ({q} + 2) ^ 2 < 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 2 * ({q} ^ 2 - 2) / ({q} + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)`"
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  Hint (strict := true) "平方が2未満であることを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.sqrtStepLarger div_neg_of_neg_of_pos

Conclusion "
### 証明を振り返る
更新前に q² − 2 が負なら、正の係数を掛けた更新後の差も負です。値を大きくしても平方は 2 未満にとどまります。
"
