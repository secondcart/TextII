import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 16
Title "負の区間の逆像は空集合"

Introduction "
出力を [−4, −1] に指定すると、第15問と同じように二つの区間が残るでしょうか。実数の平方が取り得る値を思い出してください。
"

/-- 負の区間の逆像は空集合。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  Hint "集合の外延性で、任意の入力 x について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "左辺は平方の条件、右辺は空集合への所属です。"
  Hint (hidden := true) "入力例　`change (-4 ≤ {x} ^ 2 ∧ {x} ^ 2 ≤ -1) ↔ False`"
  change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False
  Hint "同値を二方向に分けます。最初は `-4 ≤ {x} ^ 2 ∧ {x} ^ 2 ≤ -1 → False` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左側の条件を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "平方の非負性と x² ≤ -1 は矛盾します。"
  Hint (hidden := true) "入力例　`linarith [{h}.2, sq_nonneg {x}]`"
  linarith [h.2, sq_nonneg x]
  Hint "逆方向：`False` を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "矛盾から任意の命題が従います。"
  Hint (hidden := true) "入力例　`exact False.elim {h}`"
  exact False.elim h

NewTheorem TextII.sqLeTwo TextII.oneLeSq

Conclusion "
### 証明を振り返る
どの実数の平方も非負なので、−4 以上 −1 以下にはなりません。空でない区間にも逆像が空になるものがあります。ここでは平方の非負性と矛盾からの推論だけで十分で、第9・10問の排中律を使う議論は不要です。
"
