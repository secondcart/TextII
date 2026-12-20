import Game.Topics.Maps

World "Maps"
Level 24
Title "合成は一般に可換でない"

Introduction "
第22・23問で得た二つの式は、すべての入力で同じ値を返すでしょうか。写像が等しいと仮定し、第16問の方法で、違いが分かる入力を探しましょう。
"

/-- 合成は一般に可換でない。 -/
Statement : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  Hint "二つの写像が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "どの入力なら二つの合成の値が違いますか。その入力での等式を第16問の方法で取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hval := congrFun {h} 1`"
  have hval := congrFun h 1
  Hint "`{hval}` の両辺で、合成と二つの写像の定義を開きましょう。"
  Hint (hidden := true) "入力例　`simp only [Function.comp_apply, TextII.squareMap, TextII.addOne] at {hval}`"
  simp only [Function.comp_apply, TextII.squareMap, TextII.addOne] at hval
  Hint "`{hval}` の両辺を数値に直すと、本当に同じ値になりますか。"
  Hint (hidden := true) "入力例　`norm_num at {hval}`"
  norm_num at hval

Conclusion "
### 証明を振り返る
例えば入力を 1 にすると、先に 1 を足した場合は 4、先に二乗した場合は 2 です。写像が等しければこの入力でも値は一致するはずなので、二つの合成は異なります。

### 紙で考える課題

実数上で f(x) = x + 1、g(x) = x² とします。x = 0, 1, −1 のそれぞれで (g ∘ f)(x) と (f ∘ g)(x) を計算し、表にしましょう。二つの写像が異なることを判断するには、どの行だけで十分ですか。
"
