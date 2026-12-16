import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 36
Title "Cauchy列の関係：対称性"

Introduction "
Cauchy 列では、十分先の任意の二項の距離をいくらでも小さくできます。二列の同値性では、同じ番号の二項を比較します。二つの誤差を足すときは先に許容幅を分けておきます。

ここで示すのは `TextII.seqRel r q` です。
"

/-- Cauchy列の関係：対称性。 -/
Statement (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  Hint (strict := true) "正の誤差を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "仮定から添字を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} {ε} {hε} with ⟨N, hN⟩`"
  rcases h ε hε with ⟨N, hN⟩
  Hint (strict := true) "同じ添字を使います。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{N}, ?_⟩`"
  refine ⟨N, ?_⟩
  Hint (strict := true) "任意の十分先の添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "差の絶対値は順序を交換しても同じです。"
  Hint (hidden := true) (strict := true) "入力例　`rw [abs_sub_comm ({r}.val {n}) ({q}.val {n})]`"
  rw [abs_sub_comm (r.val n) (q.val n)]
  Hint (strict := true) "目標は `|↑{q} {n} - ↑{r} {n}| < {ε}` です。仮定の評価を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hN} {n} {hn}`"
  exact hN n hn

NewTheorem TextII.seqRelRefl abs_sub_comm

Conclusion "
### 証明を振り返る
二列の順序を逆にしても差の絶対値は変わりません。したがって同じ誤差に対して、もとの添字の境界をそのまま使えます。
"
