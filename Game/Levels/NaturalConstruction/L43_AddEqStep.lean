import Game.Doc.Support
import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 43
Title "加法の一致を一つ先に進める"

Introduction "
第二引数が `k` のとき二つの加法が一致するとします。後者を取る回数が一つ増えても、同じ仮定を使える形に直せますか。
"

/-- 加法の一致を一つ先に進める。 -/
Statement (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  Hint "左右の後者を外に出す二つの規則を使い、その内側を `{ih}` で書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.addRecSucc, Nat.add_succ, {ih}]`"
  rw [TextII.addRecSucc, Nat.add_succ, ih]

NewTheorem Nat.add_succ TextII.addRecEqStep
DisabledTheorem TextII.addRecEqStep

Conclusion "
### 証明を振り返る
`TextII.addRecSucc` と `Nat.add_succ` で、両辺がそれぞれ一つ手前の計算結果の後者になります。内側に帰納法の仮定を使えば両辺が一致します。
"
