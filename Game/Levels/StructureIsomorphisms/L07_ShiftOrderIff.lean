import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 7
Title "順序の保存と反映"

Introduction "
移した後の位置だけを見て、元の二数の大小を復元できるでしょうか。

`f x ≤ f y` から `x ≤ y` が従うことを、順序の反映といいます。今回は保存と反映を一つの同値にまとめます。
"

/-- 順序の保存と反映。 -/
Statement (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  Hint "左側にある二つの関数値を整数の式に直しましょう。"
  Hint (hidden := true) "入力例　`change {x} + 1 ≤ {y} + 1 ↔ {x} ≤ {y}`"
  change x + 1 ≤ y + 1 ↔ x ≤ y
  Hint "同じ数を足す操作と引く操作で、不等式を両向きに移せます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.shiftMonotone

Conclusion "
### 証明を振り返る
今回の同値では、左から右が反映、右から左が第6問の保存です。`.mp` と `.mpr` のどちらを使うかは、出発点の不等式で決まります。
"
