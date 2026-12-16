import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 18
Title "三角数の計算"

Introduction "三角数の計算。各段階で仮定とゴールの対応を確認しましょう。"

/-- 三角数の計算。 -/
Statement : TextII.tri 4 = 10 := by
  Hint "再帰定義を4から0まで展開すると10になります。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.tri
NewTheorem TextII.integersCountablyInfinite

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 再帰定義を4から0まで展開すると10になります。 Lean：`rfl`"
