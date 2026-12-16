import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 56
Title "発展：更新式の平方"

Introduction "
平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `q + 2 ≠ 0` が分かると、どの条件に使えるでしょうか。
"

/-- 発展：更新式の平方。 -/
Statement (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  Hint (strict := true) "分母は非零です。途中で使う `{q} + 2 ≠ 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : {q} + 2 ≠ 0 := by linarith`"
  have hd : q + 2 ≠ 0 := by linarith
  Hint (strict := true) "更新式を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.sqrtStep`"
  unfold TextII.sqrtStep
  Hint (strict := true) "分母を払って等式を整理します。"
  Hint (hidden := true) (strict := true) "入力例　`field_simp [{hd}] <;> ring`"
  field_simp [hd] <;> ring

NewTheorem TextII.sqrtStepDiff

Conclusion "
### 証明を振り返る
更新後の平方と 2 の差は、更新前の q² − 2 に正の係数 2/(q + 2)² を掛けたものです。したがって更新の前後で差の符号は変わりません。
"
