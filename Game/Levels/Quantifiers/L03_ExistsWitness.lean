import Game.Topics.Quantifiers

World "Quantifiers"
Level 3
Title "平方が9になる実数を選ぶ"

Introduction "
存在量化では任意の対象を取るのではなく、条件を満たす候補を自分で選びます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 平方が9になる実数を選ぶ。 -/
Statement : ∃ x : ℝ, x ^ 2 = 9 := by
  Hint (strict := true) "9 が平方数であることを使います。二つある平方根から一方だけ選びましょう。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨3, ?_⟩`"
  refine ⟨3, ?_⟩
  Hint (strict := true) "選んだ 3 を二乗すると 9 になることを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
3² = 9 が確かめられた時点で存在は証明できています。−3 も解ですが、存在だけが問われるときには解をすべて求める必要はありません。
"
