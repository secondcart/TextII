import Game.Doc.CoreObjects
import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 23
Title "有限列の符号化を計算する"

Introduction "
列を `List Bool` で表し、空列の符号を 0 とします。先頭が `false` なら残りの符号の二倍に 1 を、`true` なら二倍に 2 を足します。`[false, true]` の符号を求めるとき、どちらのビットから計算しますか。
"

/-- 有限列の符号化を計算する。 -/
Statement : TextII.binaryCode [false, true] = 5 := by
  Hint "末尾から紙で計算し、同じ計算を Lean が定義だけで実行できるか確かめます。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.binaryCode List
NewTheorem TextII.binaryWordsCountable

Conclusion "
### 証明を振り返る
まず `[]` の符号は 0 で、`[true]` の符号は `2 * 0 + 2 = 2` です。その先頭に `false` を加えると `2 * 2 + 1 = 5` になります。最後に処理した先頭のビットが、符号の偶奇を決めます。
"
