import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 35
Title "Cauchy列の関係：反射性"

Introduction "Cauchy列の関係：反射性。定義と既習の定理を一つずつ使いましょう。"

/-- Cauchy列の関係：反射性。 -/
Statement (q : TextII.CauchySeq) : TextII.seqRel q q := by
  Hint "正の誤差を取ります。"
  intro ε hε
  Hint "添字0を選びます。"
  refine ⟨0, ?_⟩
  Hint "任意の添字を取ります。"
  intro n hn
  Hint "同じ数の差と0の絶対値を簡約します。"
  simp only [sub_self, abs_zero]
  Hint "正の誤差という仮定を使います。"
  exact hε

NewDefinition TextII.CauchySeq TextII.seqRel
NewTheorem TextII.constCauchy

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
