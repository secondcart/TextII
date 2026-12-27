import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 57
Title "更新式は元より大きい"

Introduction "
正の q で q² < 2 なら、更新後の値はどちらへ動きますか。第55問の式を使えば、分数を展開し直さずに済みます。
"

/-- 更新式は元より大きい。 -/
Statement (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  Hint (strict := true) "第55問で求めた、更新前後の差の等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.sqrtStepDiff {q} {h}`"
  have he := TextII.sqrtStepDiff q h
  Hint (strict := true) "分子と分母がともに正であることから、この商の符号を示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < (2 - {q} ^ 2) / ({q} + 2) := div_pos (by linarith) (by linarith)`"
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  Hint "更新後からもとの値を引いた差が正なら、どちらが大きいでしょうか。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.sqrtStepSquare

Conclusion "
### 証明を振り返る
分子 2 − q² も分母 q + 2 も正です。したがって更新後の値はもとの q より大きくなります。
"
