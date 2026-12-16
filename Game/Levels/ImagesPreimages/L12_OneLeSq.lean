import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 12
Title "準備：半径1の下界"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方が1以上となる範囲を準備します。
"

/-- 準備：半径1の下界。 -/
Statement (x : ℝ) : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  Hint (strict := true) "一般定理に r=1 を代入します。途中で使う `1 ^ 2 ≤ {x} ^ 2 ↔ {x} ≤ -1 ∨ 1 ≤ {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.boundLeSq {x} 1 (by norm_num)`"
  have h := TextII.boundLeSq x 1 (by norm_num)
  Hint (strict := true) "途中で使う `1 ^ 2 = 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num`"
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  Hint (strict := true) "等式または同値の一方を他方に置き換えて、既知の形に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hone}] at {h}`"
  rw [hone] at h
  Hint (strict := true) "得られた同値関係を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

Conclusion "
### 証明を振り返る
平方が 1 以上なら x は −1 以下または 1 以上です。平方が小さすぎる開区間の内側だけが除かれます。
"
