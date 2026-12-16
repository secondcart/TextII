import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 5
Title "任意の法についての対称性"

Introduction "
m と n の順を交換したとき、差はどのように変化するでしょうか。元の合同を示す整数 k を取り出して、新しい証人を作ります。
"

/-- 任意の法についての対称性。 -/
Statement (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  Hint (strict := true) "二つの整数と合同関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro m n hmn`"
  intro m n hmn
  Hint (strict := true) "{m}-{n}={d}*k を満たす整数 k を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hmn} with ⟨k, hk⟩`"
  rcases hmn with ⟨k, hk⟩
  Hint (strict := true) "結論の合同関係を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint (strict := true) "新しい証人 -{k} を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨-{k}, ?_⟩`"
  refine ⟨-k, ?_⟩
  Hint (strict := true) "{hk} の両辺の符号を変えた等式です。積を正規化して証明します。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{hk}]`"
  nlinarith only [hk]

Conclusion "
### 紙の証明
m−n = dk とします。両辺の符号を反転すれば n−m = d(−k) です。−k も整数なので、n と m は同じ法で合同です。これが対称性です。
"
