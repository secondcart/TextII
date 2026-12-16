import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 33
Title "閉区間 [0,1] は非可算"

Introduction "閉区間 [0,1] は非可算。\n\nこの問題の最初の方針：得られた証明を現在の結論に適用する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 閉区間 [0,1] は非可算。 -/
Statement : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  Hint "集合の可算性はその部分型の可算性なので、閉区間への単射を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable`。変数名は画面に合わせてください。"
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable

NewTheorem TextII.intervalInj TextII.intervalNotCountable

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 集合の可算性はその部分型の可算性なので、閉区間への単射を利用します。 Lean：`exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable`"
