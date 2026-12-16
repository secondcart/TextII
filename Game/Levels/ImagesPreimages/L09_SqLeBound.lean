import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 9
Title "平方の上界と区間の同値"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

このゲームの補助定理 sqLeBound を、二つの境界を別々に示した後にまとめます。
"

/-- 平方の上界と区間の同値。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  Hint (strict := true) "同値を二方向に分けます。最初は `{x} ^ 2 ≤ {r} ^ 2 → -{r} ≤ {x} ∧ {x} ≤ {r}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "平方の上界を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "下側と上側の境界を別々に証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "第7問の定理で下側を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sqLeLower {x} {r} {hr} {h}`"
  exact TextII.sqLeLower x r hr h
  Hint (strict := true) "第8問の定理で上側を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sqLeUpper {x} {r} {hr} {h}`"
  exact TextII.sqLeUpper x r hr h
  Hint (strict := true) "逆方向：区間への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの境界を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hl, hu⟩`"
  rcases h with ⟨hl, hu⟩
  Hint (strict := true) "下側の境界から {x}+{r} の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : 0 ≤ {x} + {r} := by linarith`"
  have h1 : 0 ≤ x + r := by linarith
  Hint (strict := true) "上側の境界から {r}-{x} の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : 0 ≤ {r} - {x} := by linarith`"
  have h2 : 0 ≤ r - x := by linarith
  Hint (strict := true) "二つの非負の因子の積は非負です。途中で使う `0 ≤ ({x} + {r}) * ({r} - {x})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 ≤ ({x} + {r}) * ({r} - {x}) := mul_nonneg {h1} {h2}`"
  have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2
  Hint (strict := true) "積は r²-x² に等しいので目的の不等式が従います。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{hp}]`"
  nlinarith only [hp]

NewTheorem TextII.sqLeLower TextII.sqLeUpper

Conclusion "
### 証明を振り返る
r ≥ 0 のとき、x² ≤ r² は原点からの距離が r 以下という条件です。上下の境界を同時に満たす閉区間になります。
"
