import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 20
Title "三角数の公式：帰納法"

Introduction "
三角数の公式を自然数の割り算を使わずに表すため、両辺を 2 倍した形で証明します。
"

/-- 三角数の公式：帰納法。 -/
Statement (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  Hint (strict := true) "帰納する変数 {n} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) (strict := true) "入力例　`revert {n}`"
  revert n
  Hint (strict := true) "基底と帰納段階に分けます。帰納する変数以外の量化はそのまま残します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint (strict := true) "最初は添字が 0 の場合です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.triTwiceStep`"
  exact TextII.triTwiceStep

NewTheorem TextII.triTwiceStep

Conclusion "
### 紙の証明
n = 0 のとき両辺はともに 0 である。2T(n) = n(n+1) と仮定すれば、2T(n+1) = n(n+1)+2(n+1) = (n+1)(n+2) となるので、数学的帰納法で公式が従う。
"
