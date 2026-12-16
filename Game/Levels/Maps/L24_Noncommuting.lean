import Game.Topics.Maps

World "Maps"
Level 24
Title "合成は一般に可換でない"

Introduction "
`g ∘ f` は f を先に計算します。写像の等号を示すには、入力を一つ固定して出力が等しくなる理由を探します。

写像が異なることを示すには、値が異なる入力を一つ選べば十分です。
"

/-- 合成は一般に可換でない。 -/
Statement : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  Hint (strict := true) "二つの写像が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "入力1における値の等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hval := congrArg (fun k : ℝ → ℝ => k 1) {h}`"
  have hval := congrArg (fun k : ℝ → ℝ => k 1) h
  Hint (strict := true) "合成の定義を展開して具体的な数値の等号にします。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Function.comp_apply, TextII.squareMap, TextII.addOne] at {hval}`"
  simp only [Function.comp_apply, TextII.squareMap, TextII.addOne] at hval
  Hint (strict := true) "4と2の等号は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hval}`"
  norm_num at hval

Conclusion "
### 証明を振り返る
1 に対し、1 を足してから平方すると 4、平方してから 1 を足すと 2 です。一つの入力で値が違うので二つの合成は異なります。
"
