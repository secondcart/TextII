import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 32
Title "自然数の例：隣り合う二数を交換する"

Introduction "教科書では1と2、3と4を交換します。0始まりの Lean では2nと2n+1が交換されます。"

/-- 自然数の例：隣り合う二数を交換する。 -/
Statement (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  Hint "2n は偶数なので中側に属します。"
  have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩
  Hint "前問で証明した奇数が外側に属することを利用します。"
  have ho := TextII.succOddOutside n
  Hint "二つの値を別々に示します。"
  constructor
  Hint "偶数の入力では後続写像を使います。"
  exact TextII.sbInside Nat.succ Nat.succ (2 * n) he
  Hint "奇数の入力では後続を取ると元に戻ります。"
  have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho
  Hint "後続の等号から求める値を得ます。"
  omega

NewTheorem TextII.succOddOutside

Conclusion "ここで証明した内容を次の問題でも利用します。"
