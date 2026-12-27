import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 39
Title "再帰による加法で 0 を加える"

Introduction "
後者を繰り返すだけで加法を定められるでしょうか。Lean の `ℕ` 上で、`TextII.addRec n k` を「`n` から始めて後者を `k` 回取る」と定めます。0 回なら何が残りますか。
"

/-- 再帰による加法で 0 を加える。 -/
Statement (n : ℕ) : TextII.addRec n 0 = n := by
  Hint "第二引数が 0 のときに定義を計算して、左右が一致するか確認します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.addRec
NewTheorem TextII.addRecZero
DisabledTheorem TextII.addRecZero

Conclusion "
### 証明を振り返る
一度も後者を取らないので、出発点 `n` がそのまま残ります。`TextII.addRec n 0 = n` が再帰の初期値を定める規則です。
"
