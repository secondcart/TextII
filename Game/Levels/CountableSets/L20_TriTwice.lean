import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 20
Title "三角数の公式：帰納法"

Introduction "
第19問の計算だけで、すべての自然数について公式を主張できるでしょうか。`revert n` で n をゴールに戻し、出発点も確かめます。
"

/-- 三角数の公式：帰納法。 -/
Statement (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  Hint "帰納する変数 {n} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) "入力例　`revert {n}`"
  revert n
  Hint "和が空の場合と、最後に一項を足す段階に分けます。"
  Hint (hidden := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint "最初は添字が 0 の場合です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.triTwiceStep`"
  exact TextII.triTwiceStep

NewTheorem TextII.triTwiceStep

Conclusion "
### 紙の証明
n が 0 のとき両辺は 0 です。n で公式が成り立つと仮定すれば、第19問により n + 1 でも成り立ちます。数学的帰納法により、すべての n で `2T(n) = n(n + 1)` が成立します。
"
