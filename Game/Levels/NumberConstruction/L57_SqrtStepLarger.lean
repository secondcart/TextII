import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 57
Title "更新式は元より大きい"

Introduction "
平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2)` が分かると、どの条件に使えるでしょうか。
"

/-- 更新式は元より大きい。 -/
Statement (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  Hint (strict := true) "差の等式を利用します。途中で使う `TextII.sqrtStep {q} - {q} = (2 - {q} ^ 2) / ({q} + 2)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.sqrtStepDiff {q} {h}`"
  have he := TextII.sqrtStepDiff q h
  Hint (strict := true) "分子と分母は正です。途中で使う `0 < (2 - {q} ^ 2) / ({q} + 2)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < (2 - {q} ^ 2) / ({q} + 2) := div_pos (by linarith) (by linarith)`"
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  Hint (strict := true) "差が正なので元より大きいです。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.sqrtStepSquare

Conclusion "
### 証明を振り返る
正の q で q² < 2 なら、更新による増分の分子 2 − q² も分母 q + 2 も正です。よって更新後の有理数は元より大きくなります。
"
