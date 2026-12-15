import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 19
Title "演習28.6-D：全射性"

Introduction "二つの原像の構成を組み合わせます。"

/-- 演習28.6-D：全射性。 -/
Statement : Function.Surjective TextII.parityMap := by
  Hint "終域の任意の正の自然数を取ります。"
  intro y
  Hint "偶数かどうかを場合分けします。"
  by_cases h : y.val % 2 = 0
  Hint "偶数の原像を構成した補助定理を使います。"
  exact TextII.parityEvenPreimage y h
  Hint "奇数の原像を構成した補助定理を使います。"
  exact TextII.parityOddPreimage y h

NewTheorem TextII.parityOddPreimage

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
