import Game.Doc.Support
import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 42
Title "自作の加法と通常の加法：基底段階"

Introduction "
第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

ここで示すのは `TextII.addRec n 0 = n + 0` です。
"

/-- 自作の加法と通常の加法：基底段階。 -/
Statement (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  Hint "双方の0に関する規則を利用します。"
  Hint (hidden := true) "入力例　`rw [TextII.addRecZero, Nat.add_zero]`"
  rw [TextII.addRecZero, Nat.add_zero]

NewTheorem TextII.twoPlusTwo Nat.add_zero

Conclusion "
### 証明を振り返る
右の引数が 0 のとき、自作の加法も通常の加法も n を返します。同じ初期値を持つことが帰納法の基底です。
"
