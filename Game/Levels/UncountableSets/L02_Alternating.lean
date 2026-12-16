import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 2
Title "交互に現れる0と1"

Introduction "
`BitSeq` は自然数から Bool への関数です。0 番目から順に false と true をそれぞれ 0 と 1 のように読んでください。

二つの成分を確認するため連言を分解します。
"

/-- 交互に現れる0と1。 -/
Statement : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  Hint (strict := true) "二つの成分を確認するため連言を分解します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "0を2で割った余りは0なので false です。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide
  Hint (strict := true) "1を2で割った余りは1なので true です。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

NewDefinition TextII.alternatingSeq

Conclusion "
### 証明を振り返る
最初の二項は添字 0 と 1 に対応します。偶数位置が false、奇数位置が true という規則から、この二項の違いが分かります。
"
