import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 20
Title "三角数の公式：帰納法"

Introduction "三角数の公式：帰納法。各段階で仮定とゴールの対応を確認しましょう。"

/-- 三角数の公式：帰納法。 -/
Statement (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  Hint "基底は0の計算、帰納段階は前問の補助定理です。"
  Hint (hidden := true) "入力例：`exact Nat.rec (motive := fun k => 2 * TextII.tri k = k * (k + 1)) rfl TextII.triTwiceStep n`。変数名は画面に合わせてください。"
  exact Nat.rec (motive := fun k => 2 * TextII.tri k = k * (k + 1)) rfl TextII.triTwiceStep n

NewTheorem TextII.triTwiceStep

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 基底は0の計算、帰納段階は前問の補助定理です。 Lean：`exact Nat.rec (motive := fun k => 2 * TextII.tri k = k * (k + 1)) rfl TextII.triTwiceStep n`"
