import Game.Topics.Relations

World "Relations"
Level 2
Title "順序を逆にすると関係は成立しない"

Introduction "
第一成分と第二成分を交換すると、関係が成立するとは限りません。

式を整理して `¬2 < 1` という形で考えてみましょう。
"

/-- 順序を逆にすると関係は成立しない。 -/
Statement : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  Hint (strict := true) "非所属を大小関係の否定に変換します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change ¬ ((2 : ℕ) < 1)`"
  change ¬ ((2 : ℕ) < 1)
  Hint (strict := true) "2 < 1 が偽なので証明できます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
(2, 1) が属するためには 2 < 1 が必要です。前問の組を入れ替えるだけで、この所属は成立しなくなります。
"
