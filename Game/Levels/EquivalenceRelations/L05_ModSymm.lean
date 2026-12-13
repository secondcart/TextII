import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 5
Title "任意の法についての対称性"

Introduction "m-n=d*k なら n-m=d*(-k) です。証人の符号を変えます。"

/-- 任意の法についての対称性。表示された命題を証明してください。 -/
Statement (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  Hint "二つの整数と合同関係を仮定します。"
  intro m n hmn
  Hint "m-n=d*k を満たす整数 k を取り出します。"
  rcases hmn with ⟨k, hk⟩
  Hint "結論の合同関係を展開します。"
  unfold TextII.modRel
  Hint "新しい証人 -k を与えます。"
  refine ⟨-k, ?_⟩
  Hint "hk の両辺の符号を変えた等式です。積を正規化して証明します。"
  nlinarith only [hk]


Conclusion "法 d が変数なので、積を含む等式は nlinarith で扱いました。"
