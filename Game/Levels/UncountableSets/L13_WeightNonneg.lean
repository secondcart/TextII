import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 13
Title "重みの非負性"

Introduction "
重みを掛けて第10問の不等式を使うには、先に重みの何を確かめる必要がありますか。

`positivity` は、積やべきに現れる数の符号から式全体の符号を調べます。
"

/-- 重みの非負性。 -/
Statement (n : ℕ) : 0 ≤ TextII.weight n := by
  Hint "重みを係数と公比のべきの積に戻しましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.weight`"
  unfold TextII.weight
  Hint "2/3 も 1/3 も正です。正の数を何乗して掛け合わせても非負です。"
  Hint (hidden := true) "入力例　`positivity`"
  positivity

NewTactic «positivity»

NewTheorem Summable.mul_left

Conclusion "
### 紙の証明
各位の重みは正の数 2/3 と、正の数 1/3 の自然数乗との積です。特に 0 以上なので、不等号の向きを変えずに両辺に掛けられます。
"
