import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 40
Title "再帰による加法：後者を加える"

Introduction "
第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。
"

/-- 再帰による加法：後者を加える。 -/
Statement (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  Hint (strict := true) "第二引数が後者の場合の定義を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.addRecZero

Conclusion "
### 証明を振り返る
右の引数が k の後続なら、まず k までの加法を計算し、その結果の後続を取ります。右の引数を一つ小さくして計算する規則です。
"
