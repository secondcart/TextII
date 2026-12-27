import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 4
Title "逆写像との合成"

Introduction "
第1・2問の計算は、全単射 `e` とその逆 `e.symm` を使うとどう書けるでしょうか。

二つの合成のうち、どちらが入力側の恒等写像に当たるかも確かめましょう。
"

/-- 逆写像との合成。 -/
Statement (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  Hint "外側の写像が違う二つの等式に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "先に `e`、後に `e.symm` を使う等式は `e.symm_apply_apply` です。"
  Hint (hidden := true) "入力例　`exact TextII.shiftEquiv.symm_apply_apply {n}`"
  exact TextII.shiftEquiv.symm_apply_apply n
  Hint "先に `e.symm`、後に `e` を使う等式は `e.apply_symm_apply` です。"
  Hint (hidden := true) "入力例　`exact TextII.shiftEquiv.apply_symm_apply {n}`"
  exact TextII.shiftEquiv.apply_symm_apply n

NewTheorem TextII.shiftBijective

Conclusion "
### 証明を振り返る
`e.symm (e n)` は入力を、`e (e.symm n)` は出力を取り戻します。定義域と終域が違うときも、この順で読めます。
"
