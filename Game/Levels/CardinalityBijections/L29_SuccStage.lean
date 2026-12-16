import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 29
Title "自然数の例：集合族を帰納法で求める"

Introduction "基底と帰納段階を Nat.rec に渡します。各段階が偶数2nだけからなることを証明します。"

/-- 自然数の例：集合族を帰納法で求める。 -/
Statement (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  Hint "帰納原理に命題、基底、帰納段階、番号 n を渡します。"
  Hint (hidden := true) "入力例：`exact Nat.rec (motive := fun k => TextII.sbStage Nat.succ Nat.succ k = (\\{2 * k} : Set ℕ)) TextII.succStageZero TextII.succStageStep n`。変数名は画面に合わせてください。"
  exact Nat.rec (motive := fun k => TextII.sbStage Nat.succ Nat.succ k = ({2 * k} : Set ℕ)) TextII.succStageZero TextII.succStageStep n

NewTheorem TextII.succStageStep

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 帰納原理に命題、基底、帰納段階、番号 n を渡します。 Lean：`exact Nat.rec (motive := fun k => TextII.sbStage Nat.succ Nat.succ k = ({2 * k} : Set ℕ)) TextII.succStageZero TextII.succStageStep n`"
