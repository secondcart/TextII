import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 6
Title "任意の法についての推移性"

Introduction "
m と n、n と p の二つの合同から m と p の合同を示します。二つの差を並べ、途中の n を消す演算を考えましょう。
"

/-- 任意の法についての推移性。 -/
Statement (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  Hint (strict := true) "三つの整数と二つの関係を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro m n p hmn hnp`"
  intro m n p hmn hnp
  Hint (strict := true) "最初の証人 k を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hmn} with ⟨k, hk⟩`"
  rcases hmn with ⟨k, hk⟩
  Hint (strict := true) "次の証人 l を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hnp} with ⟨l, hl⟩`"
  rcases hnp with ⟨l, hl⟩
  Hint (strict := true) "結論を存在命題へ展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint (strict := true) "二つの証人の和を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{k} + {l}, ?_⟩`"
  refine ⟨k + l, ?_⟩
  Hint (strict := true) "二つの等式を足し、分配法則を用いれば結論が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{hk}, {hl}]`"
  nlinarith only [hk, hl]

Conclusion "
### 紙の証明
m−n = dk、n−p = dl となる整数 k, l を取ります。辺々を足せば m−p = d(k+l) です。整数 k+l が証人となるので推移性が従います。
"
