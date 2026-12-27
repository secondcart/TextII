import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 62
Title "より小さな上界を作る"

Introduction "
第61問の上界は、もっと小さくできるでしょうか。第55・56問の二つの式を、今度は平方が 2 を超える側で使います。
"

/-- より小さな上界を作る。 -/
Statement (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  Hint (strict := true) "更新後の分数は分子も分母も正です。まず値の正値性を確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < TextII.sqrtStep {s} := by unfold TextII.sqrtStep; positivity`"
  have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity
  Hint (strict := true) "第55問で、上界候補の更新前後の差を表します。"
  Hint (hidden := true) (strict := true) "入力例　`have hd := TextII.sqrtStepDiff {s} {hs}`"
  have hd := TextII.sqrtStepDiff s hs
  Hint (strict := true) "その式では分子が負で、分母が正です。商の符号を求めます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : (2 - {s} ^ 2) / ({s} + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)`"
  have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  Hint (strict := true) "次に第56問で、更新後の平方と 2 の差を表します。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.sqrtStepSquare {s} {hs}`"
  have he := TextII.sqrtStepSquare s hs
  Hint (strict := true) "平方の差を表す分数では分子と分母がともに正です。"
  Hint (hidden := true) (strict := true) "入力例　`have hpos : 0 < 2 * ({s} ^ 2 - 2) / ({s} + 2) ^ 2 := div_pos (by linarith) (by positivity)`"
  have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)
  Hint "得られた三つの結果を、正値性、減少、平方の下限の順に組み立てます。"
  Hint (hidden := true) "入力例　`exact ⟨{hp}, by linarith, by linarith⟩`"
  exact ⟨hp, by linarith, by linarith⟩

NewTheorem TextII.sqrtCutUpper

Conclusion "
### 証明を振り返る
正の s が s² > 2 を満たすなら、更新後も正で平方は 2 を超えます。しかも更新後の値は s より小さくなります。第61問を再び適用できるので、より小さい上界が得られます。
"
