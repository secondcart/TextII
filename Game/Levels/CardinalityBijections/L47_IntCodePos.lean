import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 47
Title "演習18.5-B：符号化の値は正"

Introduction "非負整数は2z+1、負整数は-2zに送ります。どちらも正の整数になります。"

/-- 演習18.5-B：符号化の値は正。 -/
Statement (z : ℤ) : 0 < TextII.intCode z := by
  Hint "z の符号で場合分けします。"
  by_cases hz : 0 ≤ z
  Hint "非負の場合の条件分岐を展開します。"
  unfold TextII.intCode
  Hint "真の分岐を選びます。"
  rw [if_pos hz]
  Hint "2z+1 が正であることを示します。"
  omega
  Hint "負の場合の条件分岐を展開します。"
  unfold TextII.intCode
  Hint "偽の分岐を選びます。"
  rw [if_neg hz]
  Hint "負の整数 z に対して -2z は正になります。"
  omega

NewTheorem TextII.posToIntInj if_pos if_neg
NewDefinition TextII.intCode

Conclusion "ここで証明した内容を次の問題でも利用します。"
