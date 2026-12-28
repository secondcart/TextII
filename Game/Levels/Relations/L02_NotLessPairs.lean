import Game.Topics.Relations

World "Relations"
Level 2
Title "順序を逆にすると関係は成立しない"

Introduction "
第1問の順序対の成分を入れ替えました。大きさを比べる向きはどう変わるでしょうか。`∉` を所属の否定として読みましょう。
"

/-- 順序を逆にすると関係は成立しない。 -/
Statement : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  Hint "この組が属するとしたら、どちらが小さいはずですか。その不等式の否定に直します。"
  Hint (hidden := true) "入力例　`change ¬ ((2 : ℕ) < 1)`"
  change ¬ ((2 : ℕ) < 1)
  Hint "自然数の大小を計算して、否定を確かめましょう。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
(2, 1) が属するためには 2 < 1 が必要です。第1問の組 (1, 2)を入れ替えるだけで、この所属は成立しなくなります。
"
