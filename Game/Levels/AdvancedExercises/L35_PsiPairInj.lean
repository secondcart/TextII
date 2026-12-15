import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 35
Title "二つの実数を比較列の組へ送る単射"

Introduction "各成分の単射性から直積上の写像の単射性を得ます。"

/-- 二つの実数を比較列の組へ送る単射。 -/
Statement : Function.Injective TextII.psiPair := by
  Hint "二つの出力が等しいと仮定します。"
  intro p q h
  Hint "二成分に分けます。"
  apply Prod.ext
  Hint "第一成分について psi の単射性を適用します。"
  apply TextII.psiInj
  Hint "出力の第一成分の等号を取ります。"
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h
  Hint "第二成分も psi の単射性を適用します。"
  apply TextII.psiInj
  Hint "出力の第二成分の等号を取ります。"
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h

NewDefinition TextII.psiPair
NewTheorem TextII.interleaveInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
