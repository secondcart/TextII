import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 36
Title "Cauchy列の関係：対称性"

Introduction "Cauchy列の関係：対称性。定義と既習の定理を一つずつ使いましょう。"

/-- Cauchy列の関係：対称性。 -/
Statement (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  Hint "正の誤差を取ります。"
  intro ε hε
  Hint "仮定から添字を得ます。"
  rcases h ε hε with ⟨N, hN⟩
  Hint "同じ添字を使います。"
  refine ⟨N, ?_⟩
  Hint "任意の十分先の添字を取ります。"
  intro n hn
  Hint "差の絶対値は順序を交換しても同じです。"
  rw [abs_sub_comm (r.val n) (q.val n)]
  Hint "仮定の評価を使います。"
  exact hN n hn

NewTheorem TextII.seqRelRefl abs_sub_comm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
