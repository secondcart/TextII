import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 5
Title "任意の法についての対称性"

Introduction "m-n=d*k なら n-m=d*(-k) です。証人の符号を変えます。"

/-- 任意の法についての対称性。表示された命題を証明してください。 -/
Statement (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  Hint "二つの整数と合同関係を仮定します。"
  Hint (hidden := true) "入力例：`intro m n hmn`。変数名は画面に合わせてください。"
  intro m n hmn
  Hint "m-n=d*k を満たす整数 k を取り出します。"
  Hint (hidden := true) "入力例：`rcases hmn with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases hmn with ⟨k, hk⟩
  Hint "結論の合同関係を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.modRel`。変数名は画面に合わせてください。"
  unfold TextII.modRel
  Hint "新しい証人 -k を与えます。"
  Hint (hidden := true) "入力例：`refine ⟨-k, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨-k, ?_⟩
  Hint "hk の両辺の符号を変えた等式です。積を正規化して証明します。"
  Hint (hidden := true) "入力例：`nlinarith only [hk]`。変数名は画面に合わせてください。"
  nlinarith only [hk]


Conclusion "法 d が変数なので、積を含む等式は nlinarith で扱いました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの整数と合同関係を仮定します。 Lean：`intro m n hmn`\n2. 仮定を分解し、必要な証人や条件を取り出す。 m-n=d*k を満たす整数 k を取り出します。 Lean：`rcases hmn with ⟨k, hk⟩`\n3. 定義を展開する。 結論の合同関係を展開します。 Lean：`unfold TextII.modRel`\n4. 現在のゴールに対応する証明操作を行う。 新しい証人 -k を与えます。 Lean：`refine ⟨-k, ?_⟩`\n5. 多項式の等式・不等式から結論を導く。 hk の両辺の符号を変えた等式です。積を正規化して証明します。 Lean：`nlinarith only [hk]`"
