import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 33
Title "閉区間 [0,1] は非可算"

Introduction "閉区間 [0,1] は非可算。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 閉区間 [0,1] は非可算。 -/
Statement : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  Hint "集合の可算性はその部分型の可算性なので、閉区間への単射を利用します。"
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable

NewTheorem TextII.intervalInj TextII.intervalNotCountable

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
