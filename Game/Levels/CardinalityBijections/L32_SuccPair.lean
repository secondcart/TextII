import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 32
Title "後続写像の例：偶数と奇数での値"

Introduction "
第30・31問を使い、偶数とそのすぐ次の奇数で構成した写像の値を調べましょう。それぞれ第15・16問のどちらの計算規則を使えますか。
"

/-- 後続写像の例：偶数と奇数での値。 -/
Statement (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  Hint (strict := true) "第30問を使い、最初の入力にはどちらの計算規則を使うか確かめましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : 2 * {n} ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * {n})).mpr ⟨{n}, rfl⟩`"
  have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩
  Hint (strict := true) "第31問を使い、もう一方の入力についても所属を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`have ho := TextII.succOddOutside {n}`"
  have ho := TextII.succOddOutside n
  Hint "二つの値を別々に示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "偶数の入力では後続写像を使います。"
  Hint (hidden := true) "入力例　`exact TextII.sbInside Nat.succ Nat.succ (2 * {n}) {he}`"
  exact TextII.sbInside Nat.succ Nat.succ (2 * n) he
  Hint (strict := true) "奇数の入力では後続を取ると元に戻ります。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.sbOutside Nat.succ Nat.succ (2 * {n} + 1) {ho}`"
  have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho
  Hint "後続の等号から求める値を得ます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.succOddOutside

Conclusion "
### 証明を振り返る
偶数 2n は内側なので後続の 2n + 1 に進みます。奇数 2n + 1 は外側なので、後続を取るとその奇数になる 2n に戻ります。できた全単射は 0 と 1、2 と 3、… を交換します。
"
