import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 40
Title "再帰による加法で後者を加える"

Introduction "
第39問から後者を取る回数を一つ増やすと、計算結果にはどの操作が加わりますか。
"

/-- 再帰による加法で後者を加える。 -/
Statement (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  Hint "`TextII.addRec` の第二引数が後者のときの定義をそのまま使えます。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.addRecSucc
DisabledTheorem TextII.addRecSucc

Conclusion "
### 証明を振り返る
`k + 1` 回進むには、`k` 回進んだ結果の後者を取ります。`TextII.addRecSucc` は、第二引数に付いた `Nat.succ` を計算結果の外側に移す規則です。
"
