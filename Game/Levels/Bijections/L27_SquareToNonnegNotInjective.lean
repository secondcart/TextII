import Game.Topics.Bijections

World "Bijections"
Level 27
Title "演習14.4(2)-A：終域を変えても非単射"

Introduction "終域を非負実数に変更した平方写像について、単射性の否定を証明します。"

/-- 演習14.4(2)-A：終域を変えても非単射。 -/
Statement : ¬ Function.Injective TextII.squareToNonneg := by
  Hint "単射性を仮定します。"
  intro hf
  Hint "前問の出力の等号から入力の等号を得ます。"
  have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual
  Hint "1 = -1 は矛盾です。"
  norm_num at hbad

NewTheorem TextII.nonnegCodomainEqual

Conclusion "終域の変更はこの写像を単射にはしません。"
