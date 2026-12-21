import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 25
Title "法3で0と4は異なる"

Introduction "
第24問で比べた二つの整数を法 3 で見ます。類が等しいと仮定すると、どんな整数の等式を満たす必要があるでしょうか。
"

/-- 法3で0と4は異なる。 -/
Statement : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  Hint "商型の等号を仮定します。"
  Hint (hidden := true) "入力例　`intro heq`"
  intro heq
  Hint (strict := true) "二つの類が一致するという仮定 {heq} から、代表元のどんな関係が得られますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : TextII.modRel 3 0 4 := Quotient.exact {heq}`"
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  Hint "差を表す整数が存在するはずです。整数と満たすべき等式を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {hr} with ⟨k, hk⟩`"
  rcases hr with ⟨k, hk⟩
  Hint "整数の一次等式が不可能であることを `omega` で示します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.q4ZeroEqFour

Conclusion "
### 証明を振り返る
0 と 4 の差は 3 の倍数ではありません。法 4 で同じ入力を法 3 では異なる出力に送るため、代表元をそのまま使う規則は破綻します。
"
