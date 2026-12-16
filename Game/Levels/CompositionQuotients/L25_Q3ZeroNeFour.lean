import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 25
Title "反例の準備：法3で0と4は異なる"

Introduction "
法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

法3では 0 - 4 が3の倍数ではありません。
"

/-- 反例の準備：法3で0と4は異なる。 -/
Statement : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  Hint (strict := true) "商型の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro heq`"
  intro heq
  Hint (strict := true) "Quotient.exact で合同関係を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : TextII.modRel 3 0 4 := Quotient.exact {heq}`"
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  Hint (strict := true) "整数の証人を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hr} with ⟨k, hk⟩`"
  rcases hr with ⟨k, hk⟩
  Hint (strict := true) "整数の一次等式が不可能であることを omega で示します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.q4ZeroEqFour

Conclusion "
### 証明を振り返る
0 と 4 の差は 3 の倍数ではありません。法 4 で同じ入力を法 3 では異なる出力に送るため、代表元をそのまま使う規則は破綻します。
"
