import Game.Topics.Relations

World "Relations"
Level 26
Title "推移性"

Introduction "
a-b = 2*k, b-c = 2*l なら a-c = 2*(k+l) です。整除関係の推移性と比較してください。
"

/-- 推移性。 -/
Statement : TextII.RelTrans TextII.evenDiff := by
  Hint (strict := true) "推移性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelTrans`"
  unfold TextII.RelTrans
  Hint (strict := true) "三つの整数と二つの関係を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint (strict := true) "{a}-{b} = 2*k を満たす k を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hab} with ⟨k, hk⟩`"
  rcases hab with ⟨k, hk⟩
  Hint (strict := true) "{b}-{c} = 2*l を満たす l を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hbc} with ⟨l, hl⟩`"
  rcases hbc with ⟨l, hl⟩
  Hint (strict := true) "結論を存在命題に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.evenDiff`"
  unfold TextII.evenDiff
  Hint (strict := true) "二つの差を足すので新しい証人 {k}+{l} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{k} + {l}, ?_⟩`"
  refine ⟨k + l, ?_⟩
  Hint (strict := true) "{hk},{hl} から {a}-{c} = 2*({k}+{l}) を線形算術で証明します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.evenDiffNotAntisymm

Conclusion "
### 紙の証明
a−b = 2k、b−c = 2l を足すと a−c = 2(k+l) です。中間の b が消え、k+l は整数です。よって最初と最後の整数の差も偶数になります。
"
