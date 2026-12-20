import Game.Topics.Maps

World "Maps"
Level 34
Title "二つの合成写像は異なる"

Introduction "
第32・33問の結果を比べると、二つの合成の違いはどこに現れますか。第24問と同じ考えで、写像が等しいという仮定から矛盾を導きましょう。
"

/-- 二つの合成写像は異なる。 -/
Statement : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  Hint "二つの写像が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの合成の違いを簡単に計算できる入力は何ですか。その点での値の等式を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hv := congrFun {h} 0`"
  have hv := congrFun h 0
  Hint "`{hv}` の中で、合成と加算・二倍の定義を開きます。"
  Hint (hidden := true) "入力例　`simp only [Function.comp_apply, TextII.addOne, TextII.doubleMap] at {hv}`"
  simp only [Function.comp_apply, TextII.addOne, TextII.doubleMap] at hv
  Hint "`{hv}` が成り立たないことを、左右の数を計算して確かめましょう。"
  Hint (hidden := true) "入力例　`norm_num at {hv}`"
  norm_num at hv

NewTheorem TextII.doubleAfterAdd TextII.differentCompositions

Conclusion "
### 紙の証明
二つの合成が等しければ、例えば 0 を入力しても値は等しいはずです。二倍してから 1 を足すと 1、1 を足してから二倍すると 2 なので矛盾します。結合律が保証するのは括弧を付け替えられることで、写像を入れ替えると結果は変わり得ます。
"
