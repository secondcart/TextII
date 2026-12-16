import Game.Topics.Relations

World "Relations"
Level 24
Title "演習10.2(2)：対称性"

Introduction "a-b = 2*k なら b-a = 2*(-k) です。証人の符号を逆にします。"

/-- 演習10.2(2)：対称性。表示された命題を証明してください。 -/
Statement : TextII.RelSymm TextII.evenDiff := by
  Hint "対称性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelSymm`。変数名は画面に合わせてください。"
  unfold TextII.RelSymm
  Hint "a,b と aRb を仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "a-b = 2*k を満たす整数 k を取り出します。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨k, hk⟩
  Hint "逆向きの関係の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.evenDiff`。変数名は画面に合わせてください。"
  unfold TextII.evenDiff
  Hint "b-a = 2*(-k) なので証人 -k を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨-k, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨-k, ?_⟩
  Hint "hk と残った等式は整数の線形算術で結び付きます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.evenDiffRefl

Conclusion "対称性は成立します。証人 -k は元の証人から作りました。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 対称性の定義を展開します。 Lean：`unfold TextII.RelSymm`\n2. 仮定を置くか、任意の対象を固定する。 a,b と aRb を仮定します。 Lean：`intro a b hab`\n3. 仮定を分解し、必要な証人や条件を取り出す。 a-b = 2*k を満たす整数 k を取り出します。 Lean：`rcases hab with ⟨k, hk⟩`\n4. 定義を展開する。 逆向きの関係の定義を展開します。 Lean：`unfold TextII.evenDiff`\n5. 現在のゴールに対応する証明操作を行う。 b-a = 2*(-k) なので証人 -k を選びます。 Lean：`refine ⟨-k, ?_⟩`\n6. 整数・自然数の線形算術を確認する。 hk と残った等式は整数の線形算術で結び付きます。 Lean：`omega`"
