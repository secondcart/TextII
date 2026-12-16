import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 25
Title "異なる先頭なら三進級数の値も異なる"

Introduction "
三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

途中で `TextII.ternary a ≤ 1 / 3` が分かると、どの条件に使えるでしょうか。
"

/-- 異なる先頭なら三進級数の値も異なる。 -/
Statement (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  Hint (strict := true) "二つの級数の値が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{a} の値は1/3以下です。途中で使う `TextII.ternary {a} ≤ 1 / 3` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h₁ := TextII.headZeroUpper {a} {ha}`"
  have h₁ := TextII.headZeroUpper a ha
  Hint (strict := true) "{b} の値は2/3以上です。途中で使う `2 / 3 ≤ TextII.ternary {b}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h₂ := TextII.headOneLower {b} {hb}`"
  have h₂ := TextII.headOneLower b hb
  Hint (strict := true) "二つの範囲は交わらないので矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.headZeroUpper TextII.headOneLower

Conclusion "
### 証明を振り返る
先頭が異なる二列の値は、一方が 1/3 以下、他方が 2/3 以上です。後ろの桁をどのように選んでもこの差は埋まりません。
"
