import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 61
Title "有理数の切断：上界の条件"

Introduction "
平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `s < x` が分かると、どの条件に使えるでしょうか。
"

/-- 有理数の切断：上界の条件。 -/
Statement (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  Hint (strict := true) "任意の切断の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "所属条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_sqrtCut] at {hx}`"
  rw [TextII.mem_sqrtCut] at hx
  Hint (strict := true) "二つの場合を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with h | h`"
  rcases hx with h | h
  Hint (strict := true) "非正なら直ちに上界以下です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "平方が2未満の場合、上界を超えると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "上界を超えるので正です。途中で使う `{s} < {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hlt : {s} < {x} := lt_of_not_ge {hn}`"
  have hlt : s < x := lt_of_not_ge hn
  Hint (strict := true) "平方を比較すると矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith [mul_pos (show 0 < {x} - {s} by linarith) (show 0 < {x} + {s} by linarith)]`"
  nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]

NewTheorem TextII.sqrtCutIsCut

Conclusion "
### 証明を振り返る
正の s で s² > 2 なら、s を超える数の平方も 2 を超えます。したがって切断に入る数はすべて s 以下で、s は上界です。
"
