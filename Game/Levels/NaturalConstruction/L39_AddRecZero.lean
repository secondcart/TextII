import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 39
Title "再帰による加法：0を加える"

Introduction "
addRec は第二引数について再帰します。0では最初の数を返し、後者では一つ小さい第二引数の結果に Nat.succ を適用します。
"

/-- 再帰による加法：0を加える。 -/
Statement (n : ℕ) : TextII.addRec n 0 = n := by
  Hint (strict := true) "第二引数が0の場合の定義です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.addRec

Conclusion "
### 証明を振り返る
再帰的な加法では、右の引数が 0 のとき左の値をそのまま返します。この値が後続の計算の出発点です。
"
