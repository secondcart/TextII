import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 35
Title "符号の反転は自身が逆写像"

Introduction "
ここからは Lean の整数 `ℤ` を使います。符号を反転する写像の逆写像として、同じ写像をもう一度使えるでしょうか。
"

/-- 符号の反転は自身が逆写像。 -/
Statement (n : ℤ) : -(-n) = n := by
  Hint "符号を二度反転した式を、環の計算で簡単にします。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.intMulExercise

Conclusion "
### 紙の証明
任意の整数 `n` に対して `−(−n) = n` です。したがって、符号反転を二度続けた写像は恒等写像で、符号反転自身が逆写像になります。
"
