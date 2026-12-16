import Game.Topics.Sets

World "Sets"
Level 1
Title "列挙した集合への所属"

Introduction "
集合は要素の集まりです。Set ℤ は整数を元とする集合の型です。1 が 1, 2, 3 からなる集合に属することを、選言と等号の証明に帰着させます。
"

/-- 列挙した集合への所属。 -/
Statement : (1 : ℤ) ∈ ({1, 2, 3} : Set ℤ) := by
  Hint (strict := true) "列挙された集合に入るとは、1、2、3 のどれかと等しいことです。まず三つの候補を並べます。"
  Hint (hidden := true) (strict := true) "入力例　`change (1 : ℤ) = 1 ∨ 1 = 2 ∨ 1 = 3`"
  change (1 : ℤ) = 1 ∨ 1 = 2 ∨ 1 = 3
  Hint (strict := true) "調べている数は 1 なので、最初の候補を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "残った等号の左右はともに 1 です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
列挙した集合に属することは、候補のどれか一つと等しいことです。1 は最初の候補に一致するので、ほかの二つと比較する必要はありません。
"
