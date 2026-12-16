import Game.Topics.Maps

World "Maps"
Level 30
Title "異なる入力が同じ値を取る"

Introduction "
平方写像を下に 1 だけずらします。定義域を非負の実数に制限すると、負の入力を取り除いても像は変わらないでしょうか。

異なる二つの実数が同じ値を取る例を構成します。
"

/-- 異なる入力が同じ値を取る。 -/
Statement : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  Hint (strict := true) "入力として1と−1を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨1, -1, ?_, ?_⟩`"
  refine ⟨1, -1, ?_, ?_⟩
  Hint (strict := true) "二つの入力は異なります。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "写像の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.shiftedSquare`"
  unfold TextII.shiftedSquare
  Hint (strict := true) "出力はどちらも0です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.shiftedRestrictedRange

Conclusion "
### 紙の証明
異なる二つの入力 1 と −1 で、平方はどちらも 1 です。そこから 1 を引くと出力はともに 0 になります。よって実数全体の上では異なる入力の値が一致し得ます。
"
