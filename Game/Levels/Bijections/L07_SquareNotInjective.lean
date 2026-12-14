import Game.Topics.Bijections

World "Bijections"
Level 7
Title "平方写像は単射でない"

Introduction "異なる入力 1 と -1 が同じ値を取ることを使います。hf の暗黙引数は出力の等号から推論されます。"

/-- 平方写像は単射でない。 -/
Statement : ¬ Function.Injective TextII.squareMap := by
  Hint "平方写像が単射だと仮定します。"
  intro hf
  Hint "前問の出力の等号を hf に渡して入力の等号を得ます。"
  have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues
  Hint "1 = -1 は矛盾です。"
  norm_num at hbad

NewTheorem TextII.squareEqualValues

Conclusion "非単射性の証明には、異なる入力で出力が一致する反例が一つあれば十分です。"
