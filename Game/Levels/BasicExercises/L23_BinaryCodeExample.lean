import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 23
Title "有限列の符号化を計算する"

Introduction "List Bool は有限0–1列です。空列は []、先頭を追加する記法は :: です。"

/-- 有限列の符号化を計算する。 -/
Statement : TextII.binaryCode [false, true] = 5 := by
  Hint "空列の符号は0、先頭1の追加は2、先頭0の追加は5です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.binaryCode
NewTheorem TextII.binaryWordsCountable

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 空列の符号は0、先頭1の追加は2、先頭0の追加は5です。 Lean：`rfl`"
