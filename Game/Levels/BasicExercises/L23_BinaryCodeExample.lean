import Game.Doc.CoreObjects
import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 23
Title "有限列の符号化を計算する"

Introduction "
有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

`List Bool` は有限0–1列です。空列は []、先頭を追加する記法は :: です。
"

/-- 有限列の符号化を計算する。 -/
Statement : TextII.binaryCode [false, true] = 5 := by
  Hint "空列の符号は0、先頭1の追加は2、先頭0の追加は5です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.binaryCode List
NewTheorem TextII.binaryWordsCountable

Conclusion "
### 証明を振り返る
空列の符号は 0 です。末尾の `true` を付けると 2、さらに先頭の `false` を付けると 2 × 2 + 1 = 5 になります。
"
