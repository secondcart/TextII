import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 48
Title "演習18.5-B：整数の符号化は単射"

Introduction "同符号なら線形等式から入力の一致を導き、異符号なら奇数と偶数の一致から矛盾を導きます。"

/-- 演習18.5-B：整数の符号化は単射。 -/
Statement : Function.Injective TextII.intCode := by
  Hint "符号化した二つの値の等号を仮定します。"
  intro a b hab
  Hint "a が非負かどうかで場合分けします。"
  by_cases ha : 0 ≤ a
  Hint "a が非負の場合に b の符号を分けます。"
  by_cases hb : 0 ≤ b
  Hint "両方とも非負の場合の式にします。"
  simp only [TextII.intCode, if_pos ha, if_pos hb] at hab
  Hint "2a+1=2b+1 から a=b を導きます。"
  omega
  Hint "a が非負、b が負の場合の式にします。"
  simp only [TextII.intCode, if_pos ha, if_neg hb] at hab
  Hint "奇数と偶数の等号は矛盾します。"
  omega
  Hint "a が負の場合に b の符号を分けます。"
  by_cases hb : 0 ≤ b
  Hint "a が負、b が非負の場合の式にします。"
  simp only [TextII.intCode, if_neg ha, if_pos hb] at hab
  Hint "偶数と奇数の等号は矛盾します。"
  omega
  Hint "両方とも負の場合の式にします。"
  simp only [TextII.intCode, if_neg ha, if_neg hb] at hab
  Hint "-2a=-2b から a=b を導きます。"
  omega

NewTheorem TextII.intCodePos

Conclusion "ここで証明した内容を次の問題でも利用します。"
