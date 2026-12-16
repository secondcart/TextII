import Game.Doc.Support
import Game.Topics.Maps

World "Maps"
Level 22
Title "足してから二乗する"

Introduction "
右にある addOne が入力に 1 を足し、その値を squareMap が受け取ります。括弧を付ける位置に注意しましょう。
"

/-- 足してから二乗する。 -/
Statement (x : ℝ) : (TextII.squareMap ∘ TextII.addOne) x = (x + 1) ^ 2 := by
  Hint (strict := true) "二乗するのは x に 1 を足した結果全体です。二つの関数を定義に戻すと左右はどうなりますか。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.addOne
NewTheorem Function.comp_apply

Conclusion "
### 紙の証明
x は最初に x+1 に移り、その値を二乗すると (x+1)² です。展開すれば x²+2x+1 です。先に 1 を足したことが、交差項 2x にも現れています。
"
