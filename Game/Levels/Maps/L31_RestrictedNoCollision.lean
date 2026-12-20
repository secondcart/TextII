import Game.Topics.Maps

World "Maps"
Level 31
Title "制限後は値の一致から入力の一致"

Introduction "
第30問と違って、今度の入力はどちらも非負です。出力が一致するとき、二乗する前の値まで一致すると言えるのはなぜでしょうか。`a.property` と `b.property` を使う箇所に注目しましょう。
"

/-- 制限後は値の一致から入力の一致。 -/
Statement (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  Hint "`{h}` を、二つの入力の実数部分を使った等式に戻しましょう。"
  Hint (hidden := true) "入力例　`change {a}.val ^ 2 - 1 = {b}.val ^ 2 - 1 at {h}`"
  change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h
  Hint (strict := true) "両辺で共通に引いた 1 を戻すと、入力のどの部分が等しいと分かりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : {a}.val ^ 2 = {b}.val ^ 2 := by linarith`"
  have hs : a.val ^ 2 = b.val ^ 2 := by linarith
  Hint (strict := true) "二乗前の値を取り戻したいので、二乗の等式の両辺に同じ関数を作用させます。何を使えますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hroot := congrArg Real.sqrt {hs}`"
  have hroot := congrArg Real.sqrt hs
  Hint "二乗した後で平方根を取っています。どちらの入力も非負なので、絶対値を残さずに元の値に戻せます。"
  Hint (hidden := true) "入力例　`rw [Real.sqrt_sq {a}.property, Real.sqrt_sq {b}.property] at {hroot}`"
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "既に得た実数の等号を使います。"
  Hint (hidden := true) "入力例　`exact {hroot}`"
  exact hroot

NewTheorem Real.sqrt_sq TextII.shiftedCollision

Conclusion "
### 紙の証明
出力が等しければ両辺に 1 を足して a² = b² を得ます。両辺の平方根を取ると |a| = |b| です。両方が非負なので a = b と分かります。第29問と合わせると、制限によって像を保ちながら値の重複をなくせたことになります。

### 紙で考える課題

x² − 1 を返す写像の定義域を [0, ∞) から [−1, ∞) に広げます。「値が等しければ入力も等しい」という主張に対する反例を一組挙げ、二つの入力がどちらも定義域に入ることを確認しましょう。
"
