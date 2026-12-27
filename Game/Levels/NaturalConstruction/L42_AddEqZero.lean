import Game.Doc.Support
import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 42
Title "再帰による加法と通常の加法の一致を 0 で確かめる"

Introduction "
第41問で調べた計算は、いつでも通常の加法と一致するでしょうか。まず、第一引数を任意の `n` にしたまま、第二引数を 0 とします。
"

/-- 再帰による加法と通常の加法の一致を 0 で確かめる。 -/
Statement (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  Hint "左辺には第39問の規則を、右辺には `Nat.add_zero` を使いましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.addRecZero, Nat.add_zero]`"
  rw [TextII.addRecZero, Nat.add_zero]

NewTheorem Nat.add_zero TextII.addRecEqZero
DisabledTheorem TextII.addRecEqZero

Conclusion "
### 証明を振り返る
再帰の初期値と通常の加法の `Nat.add_zero` を使うと、どちらも同じ `n` になります。これで第二引数に関する帰納法の基底が得られました。
"
