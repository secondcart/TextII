import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 7
Title "型で限定された内包的記法"

Introduction "
Set ℤ と書いた時点で、対象は整数に限られます。すべての集合に対する無制限な内包ではありません。
"

/-- 型で限定された内包的記法。 -/
Statement (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  Hint (strict := true) "型が整数に固定されているため、所属条件は非負性そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.allNonnegativeInts

Conclusion "
### 証明を振り返る
型を指定した内包表記では、条件を調べる対象はその型の値に限られます。今回の非負性を調べている範囲は整数全体です。
"
