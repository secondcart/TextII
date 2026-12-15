import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 31
Title "定理20.2：実数は非可算"

Introduction "定理20.2：実数は非可算。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 定理20.2：実数は非可算。 -/
Statement : ¬ Countable ℝ := by
  Hint "非可算な0–1無限列全体から実数への単射を利用します。"
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable

NewTheorem TextII.bitSeqNotCountable TextII.notCountableOfInj TextII.ternaryInj

Conclusion "定理20.2を証明しました。無限にも異なる濃度があります。"
