import Game.Topics.Maps

World "Maps"
Level 31
Title "演習13.5-D：制限後は値の一致から入力の一致"

Introduction "一般には平方の等号から元の等号は従いません。ここでは入力が非負であることを使います。"

/-- 演習13.5-D：制限後は値の一致から入力の一致。表示された命題を証明してください。 -/
Statement (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  Hint "仮定を元の実数の式に展開します。"
  Hint (hidden := true) "入力例：`change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h`。変数名は画面に合わせてください。"
  change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hs : a.val ^ 2 = b.val ^ 2 := by linarith` で、両辺から同じ定数を除いた等号を得ます。"
  have hs : a.val ^ 2 = b.val ^ 2 := by linarith
  Hint (strict := true) "両辺に平方根を適用します。"
  Hint (hidden := true) "入力例：`have hroot := congrArg Real.sqrt hs`。変数名は画面に合わせてください。"
  have hroot := congrArg Real.sqrt hs
  Hint "入力が非負なので平方根の平方を元の値に戻せます。"
  Hint (hidden := true) "入力例：`rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot`。変数名は画面に合わせてください。"
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "既に得た実数の等号を使います。"
  Hint (hidden := true) "入力例：`exact hroot`。変数名は画面に合わせてください。"
  exact hroot

NewTheorem Real.sqrt_sq TextII.shiftedCollision

Conclusion "次回の単射性につながります。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 仮定を元の実数の式に展開します。 Lean：`change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h`\n2. 後で利用する中間結果を証明する。 Lean：`have hs : a.val ^ 2 = b.val ^ 2 := by linarith`\n3. 後で利用する中間結果を証明する。 両辺に平方根を適用します。 Lean：`have hroot := congrArg Real.sqrt hs`\n4. 等式または同値を用いて書き換える。 入力が非負なので平方根の平方を元の値に戻せます。 Lean：`rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot`\n5. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n6. 得られた証明を現在の結論に適用する。 既に得た実数の等号を使います。 Lean：`exact hroot`"
