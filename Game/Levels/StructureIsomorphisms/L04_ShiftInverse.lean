import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 4
Title "逆写像との合成"

Introduction "
全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

二つの合成を別々に確認します。
"

/-- 逆写像との合成。 -/
Statement (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  Hint (strict := true) "二つの合成を別々に確認します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "逆写像を後から適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.shiftEquiv.symm_apply_apply {n}`"
  exact TextII.shiftEquiv.symm_apply_apply n
  Hint (strict := true) "逆写像を先に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.shiftEquiv.apply_symm_apply {n}`"
  exact TextII.shiftEquiv.apply_symm_apply n

NewTheorem TextII.shiftBijective

Conclusion "
### 証明を振り返る
正逆どちらの順で合成しても出発点に戻ります。二つの復元式を持つので、平行移動は入力側でも出力側でも取り消せます。
"
