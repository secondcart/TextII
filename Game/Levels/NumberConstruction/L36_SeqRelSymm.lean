import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 36
Title "Cauchy 列の関係：対称性"

Introduction "
第35問の二列を別のものにし、比較する順序を入れ替えます。差の符号が逆になっても変わらない量は何ですか。
"

/-- Cauchy 列の関係：対称性。 -/
Statement (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  Hint "誤差とその正値性を受け取ります。"
  Hint (hidden := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "仮定 `{h}` に同じ誤差を指定し、開始番号と距離の評価を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} {ε} {hε} with ⟨N, hN⟩`"
  rcases h ε hε with ⟨N, hN⟩
  Hint "差の絶対値は順序に依存しません。仮定から得た評価を使える番号を選びましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{N}, ?_⟩`"
  refine ⟨N, ?_⟩
  Hint "その番号以降の任意の項を比べます。"
  Hint (hidden := true) "入力例　`intro n hn`"
  intro n hn
  Hint "`abs_sub_comm` を使い、差の順序を仮定に合わせます。"
  Hint (hidden := true) "入力例　`rw [abs_sub_comm ({r}.val {n}) ({q}.val {n})]`"
  rw [abs_sub_comm (r.val n) (q.val n)]
  Hint "取り出した評価に、今の番号とその下限の証明を渡します。"
  Hint (hidden := true) "入力例　`exact {hN} {n} {hn}`"
  exact hN n hn

NewTheorem TextII.seqRelRefl abs_sub_comm

Conclusion "
### 証明を振り返る
差の絶対値は二列を交換しても同じです。もとの向きで使えた開始番号が、逆向きでもそのまま使えます。
"
