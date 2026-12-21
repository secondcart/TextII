import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 24
Title "法4で0と4は同値"

Introduction "
行き先を法 3 に替える前に、入力の側で 0 と 4 を比べます。法 4 で同じ類を表すことを、差の定義から示してください。
"

/-- 法4で0と4は同値。 -/
Statement : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  Hint "商型の等号を、代表元どうしの合同に帰着します。"
  Hint (hidden := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint "定義に出てくる差 0 − 4 は、4 の何倍でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨-1, ?_⟩`"
  refine ⟨-1, ?_⟩
  Hint "具体的な整数の計算を行います。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.mod4To2Surjective

Conclusion "
### 証明を振り返る
0 と 4 の差は 4 の倍数です。法 4 の類を入力とする写像は、この二つを同じ入力として扱う必要があります。
"
