import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 1
Title "1 だけ移す写像の左逆"

Introduction "
整数を数直線上で右へ 1 だけ動かします。元の位置を取り戻すには、次にどちらへ動かせばよいでしょうか。

`f n = n + 1`、`g n = n - 1` とすると、左逆の条件は `g (f n) = n` です。
"

/-- 1 だけ移す写像の左逆。 -/
Statement (n : ℤ) : (n + 1) - 1 = n := by
  Hint "整数の加減算で、二つの移動を合わせた変化を計算しましょう。"
  Hint (hidden := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
先に 1 を足し、次に 1 を引くと、どの整数から出発しても元に戻ります。これで `g` が `f` の左逆だと分かります。
"
