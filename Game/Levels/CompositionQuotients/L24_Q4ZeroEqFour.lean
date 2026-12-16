import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 24
Title "反例の準備：法4で0と4は同値"

Introduction "
法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

法4では 0 - 4 = 4 × (-1) です。
"

/-- 反例の準備：法4で0と4は同値。 -/
Statement : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  Hint (strict := true) "同値性の証明に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint (strict := true) "証人 -1 を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨-1, ?_⟩`"
  refine ⟨-1, ?_⟩
  Hint (strict := true) "具体的な整数の計算を行います。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.mod4To2Surjective

Conclusion "
### 証明を振り返る
0 と 4 の差は 4 の倍数です。法 4 の類を入力とする写像は、この二つを同じ入力として扱う必要があります。
"
