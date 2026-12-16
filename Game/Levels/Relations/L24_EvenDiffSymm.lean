import Game.Topics.Relations

World "Relations"
Level 24
Title "対称性"

Introduction "
a-b = 2*k なら b-a = 2*(-k) です。証人の符号を逆にします。

式を整理して `∀ (a b : ℤ), TextII.evenDiff a b → TextII.evenDiff b a` という形で考えてみましょう。
"

/-- 対称性。 -/
Statement : TextII.RelSymm TextII.evenDiff := by
  Hint (strict := true) "対称性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelSymm`"
  unfold TextII.RelSymm
  Hint (strict := true) "a,b と aRb を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "{a}-{b} = 2*k を満たす整数 k を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hab} with ⟨k, hk⟩`"
  rcases hab with ⟨k, hk⟩
  Hint (strict := true) "逆向きの関係の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.evenDiff`"
  unfold TextII.evenDiff
  Hint (strict := true) "{b}-{a} = 2*(-{k}) なので証人 -{k} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨-{k}, ?_⟩`"
  refine ⟨-k, ?_⟩
  Hint (strict := true) "{hk} と残った等式は整数の線形算術で結び付きます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.evenDiffRefl

Conclusion "
### 紙の証明
a−b = 2k を満たす整数 k を取ります。順序を入れ替えると b−a = −(a−b) = 2(−k) となります。−k も整数であるため、逆向きの関係も成り立ちます。
"
