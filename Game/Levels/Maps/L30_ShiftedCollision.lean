import Game.Topics.Maps

World "Maps"
Level 30
Title "異なる入力が同じ値を取る"

Introduction "
第28・29問では、得られる出力の範囲が同じでした。では、一つの出力を与える入力の個数も同じでしょうか。まず実数全体で、同じ値を返す異なる入力を探します。
"

/-- 異なる入力が同じ値を取る。 -/
Statement : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  Hint "二乗すると同じ値になる、異なる二つの実数はありますか。"
  Hint (hidden := true) "入力例　`refine ⟨1, -1, ?_, ?_⟩`"
  refine ⟨1, -1, ?_, ?_⟩
  Hint "まず、選んだ入力どうしが等しくないことを数の計算で示します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num
  Hint "写像の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.shiftedSquare`"
  unfold TextII.shiftedSquare
  Hint "二つの入力をそれぞれ二乗してから 1 を引き、出力を比べましょう。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.shiftedRestrictedRange

Conclusion "
### 紙の証明
例えば 1 と −1 は異なる実数ですが、二乗するとどちらも 1 です。そこから 1 を引くと出力はともに 0 になります。この二つの入力のうち、負の方は第29問の定義域にはありません。
"
