import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 11
Title "準備：半径2の上界"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方写像の例で使う具体的な補助定理を準備します。
"

/-- 準備：半径2の上界。 -/
Statement (x : ℝ) : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2 := by
  Hint (strict := true) "一般定理に r=2 を代入します。2 の非負性は norm_num で証明します。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.sqLeBound {x} 2 (by norm_num)`"
  have h := TextII.sqLeBound x 2 (by norm_num)
  Hint (strict := true) "2 の二乗を 4 に計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h}`"
  norm_num at h
  Hint (strict := true) "得られた同値関係が目標です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.boundLeSq

Conclusion "
### 証明を振り返る
4 = 2² なので、平方が 4 以下になる範囲は −2 から 2 までです。等号が許されるため両端も入ります。
"
