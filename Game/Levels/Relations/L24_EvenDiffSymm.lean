import Game.Topics.Relations

World "Relations"
Level 24
Title "演習10.2(2)：対称性"

Introduction "a-b = 2*k なら b-a = 2*(-k) です。証人の符号を逆にします。"

/-- 演習10.2(2)：対称性。表示された命題を証明してください。 -/
Statement : TextII.RelSymm TextII.evenDiff := by
  Hint "対称性の定義を展開します。"
  unfold TextII.RelSymm
  Hint "a,b と aRb を仮定します。"
  intro a b hab
  Hint "a-b = 2*k を満たす整数 k を取り出します。"
  rcases hab with ⟨k, hk⟩
  Hint "逆向きの関係の定義を展開します。"
  unfold TextII.evenDiff
  Hint "b-a = 2*(-k) なので証人 -k を選びます。"
  refine ⟨-k, ?_⟩
  Hint "hk と残った等式は整数の線形算術で結び付きます。"
  omega

NewTheorem TextII.evenDiffRefl

Conclusion "対称性は成立します。証人 -k は元の証人から作りました。"
