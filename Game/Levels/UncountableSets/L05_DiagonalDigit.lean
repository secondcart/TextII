import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 5
Title "演習20.3：対角成分の反転"

Introduction "f n は第n番目の列全体、f n n はその第n成分です。列の番号と成分の番号を区別しましょう。"

/-- 演習20.3：対角成分の反転。 -/
Statement (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  Hint "第n番目の列の第n成分を反転したという定義を展開します。"
  change (!(f n n)) ≠ f n n
  Hint "反転前後の値は必ず異なります。"
  exact TextII.flipNe (f n n)

NewDefinition TextII.diagonal
NewTheorem TextII.flipNe

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
