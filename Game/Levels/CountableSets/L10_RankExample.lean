import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 10
Title "整数の番号付けの具体例"

Introduction "整数の番号付けの具体例。各段階で仮定とゴールの対応を確認しましょう。"

/-- 整数の番号付けの具体例。 -/
Statement : TextII.intRank (-2) = 4 := by
  Hint "定義を実際に計算して確認します。"
  Hint (hidden := true) "入力例：`decide`。変数名は画面に合わせてください。"
  decide

NewDefinition TextII.intRank
NewTheorem TextII.intRankNonneg

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 定義を実際に計算して確認します。 Lean：`decide`"
