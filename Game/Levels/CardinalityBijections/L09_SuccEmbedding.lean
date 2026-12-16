import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 9
Title "後続写像は単射を与える"

Introduction "前回の後続写像の単射性を再利用します。後続写像は0に到達しないため全射ではありません。"

/-- 後続写像は単射を与える。 -/
Statement : TextII.SizeLE ℕ ℕ := by
  Hint "既に証明した後続写像の単射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.sizeLEOfInj Nat.succ TextII.succInjective`。変数名は画面に合わせてください。"
  exact TextII.sizeLEOfInj Nat.succ TextII.succInjective

NewTheorem TextII.sizeLEOfInj

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 既に証明した後続写像の単射性を利用します。 Lean：`exact TextII.sizeLEOfInj Nat.succ TextII.succInjective`"
