import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 43
Title "有理数全体は可算"

Introduction "有理数全体は可算。各段階で仮定とゴールの対応を確認しましょう。"

/-- 有理数全体は可算。 -/
Statement : Countable ℚ := by
  Hint "整数と正の自然数の直積からの全射を利用します。"
  exact Function.Surjective.countable TextII.fractionSurj

NewTheorem TextII.fractionSurj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
