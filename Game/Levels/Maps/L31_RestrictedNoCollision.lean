import Game.Topics.Maps

World "Maps"
Level 31
Title "制限後は値の一致から入力の一致"

Introduction "
平方写像を下に 1 だけずらします。定義域を非負の実数に制限すると、負の入力を取り除いても像は変わらないでしょうか。

一般には平方の等号から元の等号は従いません。ここでは入力が非負であることを使います。
"

/-- 制限後は値の一致から入力の一致。 -/
Statement (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  Hint (strict := true) "仮定を元の実数の式に展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {a}.val ^ 2 - 1 = {b}.val ^ 2 - 1 at {h}`"
  change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h
  Hint (strict := true) "途中で使う `↑{a} ^ 2 = ↑{b} ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : {a}.val ^ 2 = {b}.val ^ 2 := by linarith`"
  have hs : a.val ^ 2 = b.val ^ 2 := by linarith
  Hint (strict := true) "両辺に平方根を適用します。途中で使う `√(↑{a} ^ 2) = √(↑{b} ^ 2)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hroot := congrArg Real.sqrt {hs}`"
  have hroot := congrArg Real.sqrt hs
  Hint (strict := true) "入力が非負なので平方根の平方を元の値に戻せます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Real.sqrt_sq {a}.property, Real.sqrt_sq {b}.property] at {hroot}`"
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot
  Hint (strict := true) "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "既に得た実数の等号を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hroot}`"
  exact hroot

NewTheorem Real.sqrt_sq TextII.shiftedCollision

Conclusion "
### 紙の証明
出力が等しければ双方に 1 を足して a² = b² を得ます。a,b は非負なので a = b です。入力の符号が分かっているために、平方から元の値を復元できます。
"
