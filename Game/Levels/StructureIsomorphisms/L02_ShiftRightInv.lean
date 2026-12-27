import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 2
Title "1 だけ移す写像の右逆"

Introduction "
第1問と逆の順に動かしても元に戻るでしょうか。任意の出力 `n` から、それを与える入力までさかのぼってみましょう。
"

/-- 1 だけ移す写像の右逆。 -/
Statement (n : ℤ) : (n - 1) + 1 = n := by
  Hint "1 を引いた整数に 1 を足す式を整理しましょう。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.shiftLeftInv

Conclusion "
### 証明を振り返る
`f (g n) = n` なので `g` は右逆でもあります。任意の整数 `n` に対して `n - 1` が原像になります。
"
