import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 65
Title "整数から自作有理数への単射"

Introduction "整数から自作有理数への単射。定義と既習の定理を一つずつ使いましょう。"

/-- 整数から自作有理数への単射。 -/
Statement : Function.Injective TextII.intToMyRat := by
  Hint "像が等しいと仮定します。"
  intro a b h
  Hint "代表元の等号を明示します。"
  change TextII.mkRat (TextII.frac a 1 (by norm_num)) = TextII.mkRat (TextII.frac b 1 (by norm_num)) at h
  Hint "代表元の同値関係を得ます。"
  have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h
  Hint "交差積を展開します。"
  change a * 1 = 1 * b at hr
  Hint "1との積を簡約します。"
  simp only [mul_one, one_mul] at hr
  Hint "得られた等号を使います。"
  exact hr

NewDefinition TextII.intToMyRat
NewTheorem TextII.natToMyIntInj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
