import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 32
Title "自然数の例：隣り合う二数を交換する"

Introduction "
ここでは1と2、3と4を交換します。0始まりの Lean では2nと2n+1が交換されます。
"

/-- 自然数の例：隣り合う二数を交換する。 -/
Statement (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  Hint (strict := true) "2n は偶数なので中側に属します。途中で使う `2 * {n} ∈ TextII.sbStar Nat.succ Nat.succ` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : 2 * {n} ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * {n})).mpr ⟨{n}, rfl⟩`"
  have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩
  Hint (strict := true) "前問で証明した奇数が外側に属することを利用します。"
  Hint (hidden := true) (strict := true) "入力例　`have ho := TextII.succOddOutside {n}`"
  have ho := TextII.succOddOutside n
  Hint (strict := true) "二つの値を別々に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "偶数の入力では後続写像を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sbInside Nat.succ Nat.succ (2 * {n}) {he}`"
  exact TextII.sbInside Nat.succ Nat.succ (2 * n) he
  Hint (strict := true) "奇数の入力では後続を取ると元に戻ります。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.sbOutside Nat.succ Nat.succ (2 * {n} + 1) {ho}`"
  have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho
  Hint (strict := true) "後続の等号から求める値を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.succOddOutside

Conclusion "
### 証明を振り返る
偶数 2n は後続の 2n + 1 に進み、奇数 2n + 1 は直前の 2n に戻ります。構成した全単射は隣り合う二数を交換しています。
"
