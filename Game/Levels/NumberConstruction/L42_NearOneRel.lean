import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 42
Title "例26.1：定数列1と近似列は同値"

Introduction "例26.1：定数列1と近似列は同値。定義と既習の定理を一つずつ使いましょう。"

/-- 例26.1：定数列1と近似列は同値。 -/
Statement : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  Hint "任意の正の誤差を取ります。"
  intro ε hε
  Hint "逆数の評価を使います。"
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  Hint "同じ添字を取ります。"
  refine ⟨N, ?_⟩
  Hint "十分先の項を取ります。"
  intro n hn
  Hint "差を展開します。"
  change |1 - (1 + TextII.recip n)| < ε
  Hint "差は逆数の符号反転です。"
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  Hint "絶対値では符号が消えます。"
  rw [he, abs_neg]
  Hint "逆数の評価を適用します。"
  exact hN n hn

NewDefinition TextII.constSeq TextII.nearOneSeq
NewTheorem TextII.nearOneCauchy

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
