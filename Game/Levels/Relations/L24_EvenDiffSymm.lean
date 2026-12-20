import Game.Topics.Relations

World "Relations"
Level 24
Title "差が偶数となる関係：対称性"

Introduction "
二つの整数を入れ替えると、引き算の順序が逆になります。元の差が偶数だという仮定を、逆向きの差にどう生かせるでしょうか。
"

/-- 差が偶数となる関係：対称性。 -/
Statement : TextII.RelSymm TextII.evenDiff := by
  Hint "対称性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelSymm`"
  unfold TextII.RelSymm
  Hint "任意の整数の組を取り、元の順序での差が偶数だと仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "{a}-{b} = 2*k を満たす整数 k を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hab} with ⟨k, hk⟩`"
  rcases hab with ⟨k, hk⟩
  Hint "逆向きの関係の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.evenDiff`"
  unfold TextII.evenDiff
  Hint "{a} − {b} が 2 の {k} 倍なら、{b} − {a} は 2 の何倍でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨-{k}, ?_⟩`"
  refine ⟨-k, ?_⟩
  Hint "{hk} と残った等式は整数の線形算術で結び付きます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.evenDiffRefl

Conclusion "
### 紙の証明
a−b = 2k を満たす整数 k を取ります。順序を入れ替えると b−a = −(a−b) = 2(−k) となります。−k も整数であるため、逆向きの関係も成り立ちます。
"
