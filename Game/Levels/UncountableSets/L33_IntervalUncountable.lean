import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 33
Title "閉区間 [0,1] は非可算"

Introduction "
実数全体から長さ 1 の閉区間だけを切り取ると、点を列挙できるようになるでしょうか。

第31問で使った単射を第32問の単射に取り替えると、同じ議論をどの型に使えますか。
"

/-- 閉区間 [0,1] は非可算。 -/
Statement : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  Hint "集合の可算性はその部分型の可算性なので、閉区間への単射を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable`"
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable

NewTheorem TextII.intervalInj

Conclusion "
### 紙の証明
二値列全体から閉区間への単射があるので、区間に番号が振れれば二値列にも番号が振れます。これは第8問に反するので、閉区間 `[0, 1]` も非可算です。
"
