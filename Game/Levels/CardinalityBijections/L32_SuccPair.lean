import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 32
Title "自然数の例：隣り合う二数を交換する"

Introduction "教科書では1と2、3と4を交換します。0始まりの Lean では2nと2n+1が交換されます。"

/-- 自然数の例：隣り合う二数を交換する。 -/
Statement (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  Hint (strict := true) "2n は偶数なので中側に属します。"
  Hint (hidden := true) "入力例：`have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩`。変数名は画面に合わせてください。"
  have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩
  Hint (strict := true) "前問で証明した奇数が外側に属することを利用します。"
  Hint (hidden := true) "入力例：`have ho := TextII.succOddOutside n`。変数名は画面に合わせてください。"
  have ho := TextII.succOddOutside n
  Hint "二つの値を別々に示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "偶数の入力では後続写像を使います。"
  Hint (hidden := true) "入力例：`exact TextII.sbInside Nat.succ Nat.succ (2 * n) he`。変数名は画面に合わせてください。"
  exact TextII.sbInside Nat.succ Nat.succ (2 * n) he
  Hint (strict := true) "奇数の入力では後続を取ると元に戻ります。"
  Hint (hidden := true) "入力例：`have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho`。変数名は画面に合わせてください。"
  have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho
  Hint "後続の等号から求める値を得ます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.succOddOutside

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 2n は偶数なので中側に属します。 Lean：`have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩`\n2. 後で利用する中間結果を証明する。 前問で証明した奇数が外側に属することを利用します。 Lean：`have ho := TextII.succOddOutside n`\n3. 結論を構成する条件を個別に示す。 二つの値を別々に示します。 Lean：`constructor`\n4. 得られた証明を現在の結論に適用する。 偶数の入力では後続写像を使います。 Lean：`exact TextII.sbInside Nat.succ Nat.succ (2 * n) he`\n5. 後で利用する中間結果を証明する。 奇数の入力では後続を取ると元に戻ります。 Lean：`have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho`\n6. 整数・自然数の線形算術を確認する。 後続の等号から求める値を得ます。 Lean：`omega`"
