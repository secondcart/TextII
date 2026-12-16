import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 13
Title "重みの非負性"

Introduction "
桁を増やしたときに値が小さくならないことを確かめるため、重みの符号を調べます。`positivity` は積やべきの符号を因子の符号から確かめる操作です。
"

/-- 重みの非負性。 -/
Statement (n : ℕ) : 0 ≤ TextII.weight n := by
  Hint (strict := true) "重みを係数と公比のべきの積に戻しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.weight`"
  unfold TextII.weight
  Hint (strict := true) "2/3 も 1/3 も正です。正の数を何乗して掛け合わせても非負です。"
  Hint (hidden := true) (strict := true) "入力例　`positivity`"
  positivity

NewTactic «positivity»

Conclusion "
### 紙の証明
公比 1/3 は正なので、n = 0 の場合も含めて (1/3)ⁿ は正です。正の係数 2/3 を掛けた重みも正であり、特に 0 以上です。
"
