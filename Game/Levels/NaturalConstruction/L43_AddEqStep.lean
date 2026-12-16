import Game.Doc.Support
import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 43
Title "自作の加法と通常の加法：帰納段階"

Introduction "
第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

ここで示すのは `TextII.addRec n k.succ = n + k.succ` です。
"

/-- 自作の加法と通常の加法：帰納段階。 -/
Statement (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  Hint (strict := true) "双方の後者に関する再帰規則と帰納法の仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.addRecSucc, Nat.add_succ, {ih}]`"
  rw [TextII.addRecSucc, Nat.add_succ, ih]

NewTheorem TextII.addRecEqZero Nat.add_succ

Conclusion "
### 証明を振り返る
k までの結果が一致していれば、その後続も一致します。両方の加法が同じ再帰規則に従うので、等式を一つ先へ進められます。
"
