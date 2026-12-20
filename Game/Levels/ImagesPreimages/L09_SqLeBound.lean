import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 9
Title "平方の上界と区間の同値"

Introduction "
第7・8問で、平方が r² 以下なら入力は [−r, r] に入ると分かりました。逆向きも成り立つでしょうか。区間の両端からの距離を掛けると、平方の差が現れます。
"

/-- 平方の上界と区間の同値。 -/
Statement (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  Hint "同値を二方向に分けます。最初は `{x} ^ 2 ≤ {r} ^ 2 → -{r} ≤ {x} ∧ {x} ≤ {r}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "平方の上界を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "下側と上側の境界を別々に証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第7問の定理で下側を証明します。"
  Hint (hidden := true) "入力例　`exact TextII.sqLeLower {x} {r} {hr} {h}`"
  exact TextII.sqLeLower x r hr h
  Hint "第8問の定理で上側を証明します。"
  Hint (hidden := true) "入力例　`exact TextII.sqLeUpper {x} {r} {hr} {h}`"
  exact TextII.sqLeUpper x r hr h
  Hint "逆方向：区間への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二つの境界を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hl, hu⟩`"
  rcases h with ⟨hl, hu⟩
  Hint (strict := true) "下側の境界から {x}+{r} の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : 0 ≤ {x} + {r} := by linarith`"
  have h1 : 0 ≤ x + r := by linarith
  Hint (strict := true) "上側の境界から {r}-{x} の非負性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : 0 ≤ {r} - {x} := by linarith`"
  have h2 : 0 ≤ r - x := by linarith
  Hint (strict := true) "両端からの距離が非負なら、その積について何が言えますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 ≤ ({x} + {r}) * ({r} - {x}) := mul_nonneg {h1} {h2}`"
  have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2
  Hint "積は r²-x² に等しいので目的の不等式が従います。"
  Hint (hidden := true) "入力例　`nlinarith only [{hp}]`"
  nlinarith only [hp]

NewTheorem TextII.sqLeUpper

Conclusion "
### 証明を振り返る
順方向は第7・8問を通じて排中律を使っています。逆方向では区間の両端からの距離 x + r と r − x がともに非負です。その積 r² − x² も非負なので、x² ≤ r² が従います。
"
