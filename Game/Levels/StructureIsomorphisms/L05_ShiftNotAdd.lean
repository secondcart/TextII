import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 5
Title "全単射でも加法を保たない"

Introduction "
第3問の全単射で、二数の和を移した結果と、二数を別々に移して足した結果は一致するでしょうか。

`TextII.PreservesAdd f` は、この等式がすべての入力の組で成り立つという条件です。
"

/-- 全単射でも加法を保たない。 -/
Statement : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  Hint "どの二数についても加法を保つと仮定しましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "左右の違いが計算しやすい二数を選び、仮定をその組に使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 := {h} 0 0`"
  have h0 := h 0 0
  Hint "式の中の各出力を、入力に 1 を足した整数に書き換えましょう。"
  Hint (hidden := true) "入力例　`change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at {h0}`"
  change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0
  Hint "左辺と右辺をそれぞれ計算し、仮定から矛盾を導きましょう。"
  Hint (hidden := true) "入力例　`norm_num at {h0}`"
  norm_num at h0

NewDefinition TextII.PreservesAdd
NewTheorem TextII.shiftInverse

Conclusion "
### 紙の証明
例えば二数をともに 0 とします。和を移すと 1 ですが、別々に移して足すと 2 です。この全単射は加法を保ちません。

ここで調べたのは一つの写像です。整数から整数への別の写像、例えば恒等写像は加法を保ちます。
"
