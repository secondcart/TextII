import Game.Topics.Bijections

World "Bijections"
Level 7
Title "平方写像は単射でない"

Introduction "
異なる入力 1 と -1 が同じ値を取ることを使います。hf の暗黙引数は出力の等号から推論されます。
"

/-- 平方写像は単射でない。 -/
Statement : ¬ Function.Injective TextII.squareMap := by
  Hint (strict := true) "平方写像が単射だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "前問の出力の等号を {hf} に渡して入力の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (1 : ℝ) = -1 := {hf} TextII.squareEqualValues`"
  have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues
  Hint (strict := true) "1 = -1 は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.squareEqualValues

Conclusion "
### 証明を振り返る
単射と仮定すると、平方の等しい 1 と −1 が等しいことになります。この矛盾から実数全体での単射性が否定されます。
"
