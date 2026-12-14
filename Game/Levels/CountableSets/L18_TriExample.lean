import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 18
Title "三角数の計算"

Introduction "三角数の計算。各段階で仮定とゴールの対応を確認しましょう。"

/-- 三角数の計算。 -/
Statement : TextII.tri 4 = 10 := by
  Hint "再帰定義を4から0まで展開すると10になります。"
  rfl

NewDefinition TextII.tri
NewTheorem TextII.integersCountablyInfinite

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
