import Game.Topics.Quantifiers

World "Quantifiers"
Level 3
Title "平方が9になる実数を選ぶ"

Introduction "
第1問では任意の実数を受け取りました。平方が 9 になる実数が存在すると示すときは、誰がその数を選ぶのでしょうか。自分で選んだ値を式に代入して確かめましょう。
"

/-- 平方が9になる実数を選ぶ。 -/
Statement : ∃ x : ℝ, x ^ 2 = 9 := by
  Hint "9 が平方数であることを使います。二つある平方根から一方だけ選びましょう。"
  Hint (hidden := true) "入力例　`refine ⟨3, ?_⟩`"
  refine ⟨3, ?_⟩
  Hint "選んだ 3 を二乗すると 9 になることを確認します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
3² = 9 が確かめられた時点で存在は証明できています。−3 も解ですが、存在だけが問われるときには解をすべて求める必要はありません。
"
