import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 62
Title "平方が2より大きいときの更新式"

Introduction "
平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `0 < TextII.sqrtStep s` が分かると、どの条件に使えるでしょうか。
"

/-- 平方が2より大きいときの更新式。 -/
Statement (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  Hint (strict := true) "正の数の商なので更新式は正です。途中で使う `0 < TextII.sqrtStep {s}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < TextII.sqrtStep {s} := by unfold TextII.sqrtStep; positivity`"
  have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity
  Hint (strict := true) "途中で使う `TextII.sqrtStep {s} - {s} = (2 - {s} ^ 2) / ({s} + 2)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hd := TextII.sqrtStepDiff {s} {hs}`"
  have hd := TextII.sqrtStepDiff s hs
  Hint (strict := true) "差の右辺は負です。途中で使う `(2 - {s} ^ 2) / ({s} + 2) < 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : (2 - {s} ^ 2) / ({s} + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)`"
  have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  Hint (strict := true) "平方の差の公式です。途中で使う `TextII.sqrtStep {s} ^ 2 - 2 = 2 * ({s} ^ 2 - 2) / ({s} + 2) ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.sqrtStepSquare {s} {hs}`"
  have he := TextII.sqrtStepSquare s hs
  Hint (strict := true) "平方の差は正です。途中で使う `0 < 2 * ({s} ^ 2 - 2) / ({s} + 2) ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hpos : 0 < 2 * ({s} ^ 2 - 2) / ({s} + 2) ^ 2 := div_pos (by linarith) (by positivity)`"
  have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)
  Hint (strict := true) "三つの条件をまとめます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hp}, by linarith, by linarith⟩`"
  exact ⟨hp, by linarith, by linarith⟩

NewTheorem TextII.sqrtCutUpper

Conclusion "
### 証明を振り返る
正の上界候補 s の平方が 2 より大きいとき、更新による増分は負です。更新後も正で平方は 2 を超えるので、さらに小さい上界が得られます。
"
