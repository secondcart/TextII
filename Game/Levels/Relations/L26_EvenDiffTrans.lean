import Game.Topics.Relations

World "Relations"
Level 26
Title "差が偶数となる関係：推移性"

Introduction "
第19問では二つの整除関係をつなぎました。今度は `a - b` と `b - c` が偶数だという二つの等式を使って、両端の差を調べます。
"

/-- 差が偶数となる関係：推移性。 -/
Statement : TextII.RelTrans TextII.evenDiff := by
  Hint "推移性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelTrans`"
  unfold TextII.RelTrans
  Hint "三つの整数と二つの関係を導入します。"
  Hint (hidden := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint "{a}-{b} = 2*k を満たす k を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hab} with ⟨k, hk⟩`"
  rcases hab with ⟨k, hk⟩
  Hint "{b}-{c} = 2*l を満たす l を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hbc} with ⟨l, hl⟩`"
  rcases hbc with ⟨l, hl⟩
  Hint "結論を存在命題に展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.evenDiff`"
  unfold TextII.evenDiff
  Hint "二つの差から中間の {b} を消すにはどうしますか。両端の差を表す倍率を {k} と {l} で書きましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{k} + {l}, ?_⟩`"
  refine ⟨k + l, ?_⟩
  Hint "二つの等式 {hk} と {hl} から、選んだ倍率が正しいことを整数の計算で示しましょう。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.evenDiffNotAntisymm

Conclusion "
### 紙の証明
a−b = 2k、b−c = 2l を足すと a−c = 2(k+l) です。中間の b が消え、k+l は整数です。よって最初と最後の整数の差も偶数になります。
"
