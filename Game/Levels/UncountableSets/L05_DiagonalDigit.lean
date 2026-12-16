import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 5
Title "対角成分の反転"

Introduction "
f n は第n番目の列全体、f n n はその第n成分です。列の番号と成分の番号を区別しましょう。
"

/-- 対角成分の反転。 -/
Statement (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  Hint (strict := true) "第n番目の列の第n成分を反転したという定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`change (!({f} {n} {n})) ≠ {f} {n} {n}`"
  change (!(f n n)) ≠ f n n
  Hint (strict := true) "反転前後の値は必ず異なります。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.flipNe ({f} {n} {n})`"
  exact TextII.flipNe (f n n)

NewDefinition TextII.diagonal
NewTheorem TextII.flipNe

Conclusion "
### 紙の証明
第 n 行の n 番目の値は false または true である。対角列の n 番目ではこの値を反転してある。どちらの場合も反転後の値は元の値と異なる。
"
