import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 33
Title "閉区間 [0,1] は非可算"

Introduction "
三進符号の値は 0 以上 1 以下でした。今度は終域をこの閉区間に絞っても単射であるという結果を使いましょう。
"

/-- 閉区間 [0,1] は非可算。 -/
Statement : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  Hint (strict := true) "集合の可算性はその部分型の可算性なので、閉区間への単射を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable`"
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable

NewTheorem TextII.intervalInj TextII.intervalNotCountable

Conclusion "
### 紙の証明
閉区間が可算なら、二値列から閉区間への単射に閉区間の番号付けを続けて、二値列全体にも番号を付けられる。これは二値列の非可算性に反する。
"
