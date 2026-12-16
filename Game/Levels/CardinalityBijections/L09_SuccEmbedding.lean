import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 9
Title "後続写像は単射を与える"

Introduction "
`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

前回の後続写像の単射性を再利用します。後続写像は0に到達しないため全射ではありません。
"

/-- 後続写像は単射を与える。 -/
Statement : TextII.SizeLE ℕ ℕ := by
  Hint (strict := true) "既に証明した後続写像の単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sizeLEOfInj Nat.succ TextII.succInjective`"
  exact TextII.sizeLEOfInj Nat.succ TextII.succInjective

NewTheorem TextII.sizeLEOfInj

Conclusion "
### 証明を振り返る
後続写像は自然数を一つずつずらすため、出力が重なりません。0 を使わなくても単射による比較には十分です。
"
