import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 23
Title "有限列の符号化を計算する"

Introduction "List Bool は有限0–1列です。空列は []、先頭を追加する記法は :: です。"

/-- 有限列の符号化を計算する。 -/
Statement : TextII.binaryCode [false, true] = 5 := by
  Hint "空列の符号は0、先頭1の追加は2、先頭0の追加は5です。"
  rfl

NewDefinition TextII.binaryCode
NewTheorem TextII.binaryWordsCountable

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
