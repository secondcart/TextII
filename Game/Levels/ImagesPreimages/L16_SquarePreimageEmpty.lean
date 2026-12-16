import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 16
Title "負の区間の逆像は空集合"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

どの実数も負の平方を持たないので、負の区間に到達する入力は存在しません。
"

/-- 負の区間の逆像は空集合。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "左辺は平方の条件、右辺は空集合への所属です。"
  Hint (hidden := true) (strict := true) "入力例　`change (-4 ≤ {x} ^ 2 ∧ {x} ^ 2 ≤ -1) ↔ False`"
  change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False
  Hint (strict := true) "同値を二方向に分けます。最初は `-4 ≤ {x} ^ 2 ∧ {x} ^ 2 ≤ -1 → False` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左側の条件を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "平方の非負性と x² ≤ -1 は矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [{h}.2, sq_nonneg {x}]`"
  linarith [h.2, sq_nonneg x]
  Hint (strict := true) "逆方向：False を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "矛盾から任意の命題が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim {h}`"
  exact False.elim h

Conclusion "
### 証明を振り返る
平方は負になりません。−4 以上 −1 以下の数を出力する実数は存在しないので、この空でない区間の逆像は空集合です。
"
