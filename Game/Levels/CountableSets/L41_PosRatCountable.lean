import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 41
Title "正の有理数は可算"

Introduction "正の有理数は可算。各段階で仮定とゴールの対応を確認しましょう。"

/-- 正の有理数は可算。 -/
Statement : Countable TextII.PosRat := by
  Hint "正の自然数の組の可算性と全射性を利用します。"
  exact Function.Surjective.countable TextII.posFractionSurj

NewTheorem TextII.posFractionSurj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
