import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 34
Title "定数列はCauchy列"

Introduction "定数列はCauchy列。定義と既習の定理を一つずつ使いましょう。"

/-- 定数列はCauchy列。 -/
Statement (a : ℚ) : TextII.RatCauchy (fun _ => a) := by
  Hint "任意の正の有理数を取ります。"
  intro ε hε
  Hint "添字0で十分です。"
  refine ⟨0, ?_⟩
  Hint "十分先の二項を取ります。"
  intro m n hm hn
  Hint "無名関数を展開します。"
  change |a - a| < ε
  Hint "同じ数の差と0の絶対値を簡約します。"
  simp only [sub_self, abs_zero]
  Hint "正の誤差という仮定を使います。"
  exact hε

NewDefinition TextII.RatCauchy
NewTheorem TextII.ratMulHalf

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
