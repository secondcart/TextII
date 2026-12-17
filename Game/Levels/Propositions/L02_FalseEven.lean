import Game.Topics.Propositions

World "Propositions"
Level 2
Title "偽な命題：7は偶数ではない"

Introduction "
`Even (7 : ℤ)` は「7 は偶数である」という命題です。偽であっても命題です。これが偽だと示すには、否定 `¬ Even (7 : ℤ)` を証明します。

Lean で否定 `¬ P` は `P → False` を意味します。そこで、`P` が成り立つと仮定して矛盾を導きます。7 が偶数なら、ある整数 `k` について `7 = k + k` となるはずです。そのような整数はあるでしょうか。
"

/-- 偽な命題：7は偶数ではない。 -/
Statement : ¬ Even (7 : ℤ) := by
  Hint "偶数だと仮定し、7 を同じ整数二つの和に書けるか考えます。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "偶数という仮定から、半分に当たる整数と、二倍すれば 7 になるという等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint "二倍して 7 になる数は 3 と 4 の間にあります。整数の範囲では不可能です。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTactic intro rcases omega
NewDefinition Not Even

Conclusion "
### 紙の証明
7が偶数だとすると整数 k があり、7 = k + k = 2k です。しかし7は2で割り切れません。矛盾です。
`intro` は否定の仮定を導入し、`rcases` は存在の証人と条件を取り出し、`omega` は整数の線形算術で不可能性を確認しました。証明できないから偽なのではなく、否定を証明したので偽と分かります。
"
