import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 39
Title "再帰による加法：0を加える"

Introduction "addRec は第二引数について再帰します。0では最初の数を返し、後者では一つ小さい第二引数の結果に Nat.succ を適用します。"

/-- 再帰による加法：0を加える。 -/
Statement (n : ℕ) : TextII.addRec n 0 = n := by
  Hint "第二引数が0の場合の定義です。"
  rfl

NewDefinition TextII.addRec

Conclusion "再帰による加法：0を加えるを証明できました。"
