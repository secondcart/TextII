import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 6
Title "任意の法についての推移性"

Introduction "
m と n、n と p がそれぞれ法 d で合同だとします。二つの差をどう組み合わせれば、中間の n が消えるでしょうか。最後に二つの等式を使うときは、第5問の `nlinarith only` に続く角括弧に、両方の仮定を並べます。
"

/-- 任意の法についての推移性。 -/
Statement (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  Hint "三つの整数と二つの関係を導入します。"
  Hint (hidden := true) "入力例　`intro m n p hmn hnp`"
  intro m n p hmn hnp
  Hint "最初の証人 k を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hmn} with ⟨k, hk⟩`"
  rcases hmn with ⟨k, hk⟩
  Hint "次の証人 l を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hnp} with ⟨l, hl⟩`"
  rcases hnp with ⟨l, hl⟩
  Hint "結論を存在命題へ展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint "中間の {n} を消すには、{k} と {l} をどのように組み合わせればよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨{k} + {l}, ?_⟩`"
  refine ⟨k + l, ?_⟩
  Hint "{hk} と {hl} を使い、両端の差についての等式を確かめましょう。"
  Hint (hidden := true) "入力例　`nlinarith only [{hk}, {hl}]`"
  nlinarith only [hk, hl]

Conclusion "
### 紙の証明
m − n = dk、n − p = dl となる整数 k, l を取ります。二つの等式を足すと中間の n が消え、m − p = dk + dl = d(k + l) です。`nlinarith only [hk, hl]` で使った二つの等式は、この計算の出発点です。
"
