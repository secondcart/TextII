import Game.Topics.Propositions

World "Propositions"
Level 2
Title "偽な命題：7は偶数ではない"

Introduction "
`Even (7 : ℤ)` は7が偶数であるという命題です。偽であっても命題です。Leanでその偽性を示すには、否定 `¬ Even (7 : ℤ)` を証明します。
`¬ P` は `P → False` の意味です。整数の偶数性は、ある整数 `k` について `7 = k + k` となることです。仮定からその整数を取り出し、矛盾を導きましょう。
"

/-- 偽な命題：7は偶数ではない。 -/
Statement : ¬ Even (7 : ℤ) := by
  Hint (strict := true) "偶数だと仮定し、7 を同じ整数二つの和に書けるか考えます。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "偶数という仮定から、半分に当たる整数と、二倍すれば 7 になるという等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "二倍して 7 になる数は 3 と 4 の間にあります。整数の範囲では不可能です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTactic intro rcases omega
NewDefinition Even

Conclusion "
### 紙の証明
7が偶数だとすると整数 k があり、7 = k + k = 2k です。しかし7は2で割り切れません。矛盾です。
`intro` は否定の仮定を導入し、`rcases` は存在の証人と条件を取り出し、`omega` は整数の線形算術で不可能性を確認しました。証明できないから偽なのではなく、否定を証明したので偽と分かります。
"
