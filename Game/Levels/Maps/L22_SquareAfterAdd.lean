import Game.Doc.Support
import Game.Topics.Maps

World "Maps"
Level 22
Title "足してから二乗する"

Introduction "
`TextII.addOne` は実数に 1 を足します。これを平方写像と組み合わせます。右側の写像から順にたどると、どこまでが二乗の対象になるでしょうか。
"

/-- 足してから二乗する。 -/
Statement (x : ℝ) : (TextII.squareMap ∘ TextII.addOne) x = (x + 1) ^ 2 := by
  Hint "合成の右側の写像が返す値を、左側の写像のどこに入れますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.addOne
NewTheorem Function.comp_apply

Conclusion "
### 紙の証明
x は最初に x+1 に移り、その値を二乗すると (x+1)² です。展開すれば x²+2x+1 です。先に 1 を足したことが、交差項 2x にも現れています。
"
