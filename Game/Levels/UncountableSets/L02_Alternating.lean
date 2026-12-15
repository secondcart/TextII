import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 2
Title "交互に現れる0と1"

Introduction "交互に現れる0と1。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 交互に現れる0と1。 -/
Statement : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  Hint "二つの成分を確認するため連言を分解します。"
  constructor
  Hint "0を2で割った余りは0なので false です。"
  decide
  Hint "1を2で割った余りは1なので true です。"
  decide

NewDefinition TextII.alternatingSeq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
