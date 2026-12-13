import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 6
Title "任意の法についての推移性"

Introduction "m-n=d*k と n-p=d*l を足すと m-p=d*(k+l) です。"

/-- 任意の法についての推移性。表示された命題を証明してください。 -/
Statement (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  Hint "三つの整数と二つの関係を導入します。"
  intro m n p hmn hnp
  Hint "最初の証人 k を取り出します。"
  rcases hmn with ⟨k, hk⟩
  Hint "次の証人 l を取り出します。"
  rcases hnp with ⟨l, hl⟩
  Hint "結論を存在命題へ展開します。"
  unfold TextII.modRel
  Hint "二つの証人の和を選びます。"
  refine ⟨k + l, ?_⟩
  Hint "二つの等式を足し、分配法則を用いれば結論が得られます。"
  nlinarith only [hk, hl]


Conclusion "前回の偶数差と同様、証人の和を選びました。"
