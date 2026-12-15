import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 66
Title "有理数から自作実数への単射"

Introduction "有理数から自作実数への単射。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数から自作実数への単射。 -/
Statement : Function.Injective TextII.ratToMyReal := by
  Hint "像の等号を仮定します。"
  intro q r h
  Hint "異なる有理数だと仮定します。"
  by_contra hne
  Hint "商型の等号から代表元の同値性を得ます。"
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  Hint "異なる定数列が同値でないことに矛盾します。"
  exact TextII.constNotRel q r hne hr

NewDefinition TextII.ratToMyReal
NewTheorem TextII.intToMyRatInj TextII.ratToMyRealInj

Conclusion "この問題をクリアしました。次は構造と同型の学習に進みましょう。"
