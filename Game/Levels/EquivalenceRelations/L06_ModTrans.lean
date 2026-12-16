import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 6
Title "任意の法についての推移性"

Introduction "m-n=d*k と n-p=d*l を足すと m-p=d*(k+l) です。"

/-- 任意の法についての推移性。表示された命題を証明してください。 -/
Statement (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  Hint "三つの整数と二つの関係を導入します。"
  Hint (hidden := true) "入力例：`intro m n p hmn hnp`。変数名は画面に合わせてください。"
  intro m n p hmn hnp
  Hint "最初の証人 k を取り出します。"
  Hint (hidden := true) "入力例：`rcases hmn with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases hmn with ⟨k, hk⟩
  Hint "次の証人 l を取り出します。"
  Hint (hidden := true) "入力例：`rcases hnp with ⟨l, hl⟩`。変数名は画面に合わせてください。"
  rcases hnp with ⟨l, hl⟩
  Hint "結論を存在命題へ展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.modRel`。変数名は画面に合わせてください。"
  unfold TextII.modRel
  Hint "二つの証人の和を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨k + l, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨k + l, ?_⟩
  Hint "二つの等式を足し、分配法則を用いれば結論が得られます。"
  Hint (hidden := true) "入力例：`nlinarith only [hk, hl]`。変数名は画面に合わせてください。"
  nlinarith only [hk, hl]


Conclusion "前回の偶数差と同様、証人の和を選びました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 三つの整数と二つの関係を導入します。 Lean：`intro m n p hmn hnp`\n2. 仮定を分解し、必要な証人や条件を取り出す。 最初の証人 k を取り出します。 Lean：`rcases hmn with ⟨k, hk⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 次の証人 l を取り出します。 Lean：`rcases hnp with ⟨l, hl⟩`\n4. 定義を展開する。 結論を存在命題へ展開します。 Lean：`unfold TextII.modRel`\n5. 現在のゴールに対応する証明操作を行う。 二つの証人の和を選びます。 Lean：`refine ⟨k + l, ?_⟩`\n6. 多項式の等式・不等式から結論を導く。 二つの等式を足し、分配法則を用いれば結論が得られます。 Lean：`nlinarith only [hk, hl]`"
