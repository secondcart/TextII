import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 38
Title "Cauchy列の関係：推移性"

Introduction "Cauchy列の関係：推移性。定義と既習の定理を一つずつ使いましょう。"

/-- Cauchy列の関係：推移性。 -/
Statement (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  Hint "正の誤差を取ります。"
  intro ε hε
  Hint "半分も正です。"
  have hh : 0 < ε / 2 := by linarith
  Hint "第一の同値性を半分の誤差で使います。"
  rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩
  Hint "第二の同値性も同様に使います。"
  rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩
  Hint "両方を満たす最大の添字を選びます。"
  refine ⟨max N₁ N₂, ?_⟩
  Hint "十分先の項を取ります。"
  intro n hn
  Hint "第一の評価を得ます。"
  have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)
  Hint "第二の評価を得ます。"
  have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)
  Hint "二つの誤差を足します。"
  exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb

NewTheorem TextII.halfErrorBound

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
