import Game.Topics.Maps

World "Maps"
Level 31
Title "演習13.5-D：制限後は値の一致から入力の一致"

Introduction "一般には平方の等号から元の等号は従いません。ここでは入力が非負であることを使います。"

/-- 演習13.5-D：制限後は値の一致から入力の一致。表示された命題を証明してください。 -/
Statement (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  Hint "仮定を元の実数の式に展開します。"
  change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h
  Hint "`have hs : a.val ^ 2 = b.val ^ 2 := by linarith` で、両辺から同じ定数を除いた等号を得ます。"
  have hs : a.val ^ 2 = b.val ^ 2 := by linarith
  Hint "両辺に平方根を適用します。"
  have hroot := congrArg Real.sqrt hs
  Hint "入力が非負なので平方根の平方を元の値に戻せます。"
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot
  Hint "部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "既に得た実数の等号を使います。"
  exact hroot

NewTheorem Real.sqrt_sq TextII.shiftedCollision

Conclusion "次回の単射性につながります。"
