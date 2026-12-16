import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 31
Title "定理20.2：実数は非可算"

Introduction "定理20.2：実数は非可算。\n\nこの問題の最初の方針：得られた証明を現在の結論に適用する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 定理20.2：実数は非可算。 -/
Statement : ¬ Countable ℝ := by
  Hint "非可算な0–1無限列全体から実数への単射を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable`。変数名は画面に合わせてください。"
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable

NewTheorem TextII.bitSeqNotCountable TextII.notCountableOfInj TextII.ternaryInj

Conclusion "定理20.2を証明しました。無限にも異なる濃度があります。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 非可算な0–1無限列全体から実数への単射を利用します。 Lean：`exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable`"
