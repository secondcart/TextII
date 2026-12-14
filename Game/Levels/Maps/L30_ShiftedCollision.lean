import Game.Topics.Maps

World "Maps"
Level 30
Title "演習13.5-C：異なる入力が同じ値を取る"

Introduction "異なる二つの実数が同じ値を取る例を構成します。"

/-- 演習13.5-C：異なる入力が同じ値を取る。表示された命題を証明してください。 -/
Statement : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  Hint "入力として1と−1を選びます。"
  refine ⟨1, -1, ?_, ?_⟩
  Hint "二つの入力は異なります。"
  norm_num
  Hint "写像の定義を展開します。"
  unfold TextII.shiftedSquare
  Hint "出力はどちらも0です。"
  norm_num

NewTheorem TextII.shiftedRestrictedRange

Conclusion "次回の単射性の否定に対応します。"
