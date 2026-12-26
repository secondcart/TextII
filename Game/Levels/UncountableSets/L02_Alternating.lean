import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 2
Title "交互に現れる 0 と 1"

Introduction "
第1問の定数列とは違い、添字を一つ進めるたびに値が切り替わる列を作ります。

`TextII.alternatingSeq` は添字を 2 で割った余りが 1 かを判定します。第 0 成分と第 1 成分はどちらが 1 でしょうか。
"

/-- 交互に現れる 0 と 1。 -/
Statement : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  Hint "二つの成分を確認するため連言を分解します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "0を2で割った余りは0なので `false` です。"
  Hint (hidden := true) "入力例　`decide`"
  decide
  Hint "1を2で割った余りは1なので `true` です。"
  Hint (hidden := true) "入力例　`decide`"
  decide

NewDefinition TextII.alternatingSeq

Conclusion "
### 証明を振り返る
偶数番の余りは 0、奇数番の余りは 1 です。`decide` で確かめた二つの値を順に読むと、列は 0、1、0、1、… と始まります。
"
