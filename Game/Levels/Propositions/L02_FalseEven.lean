import Game.Topics.Propositions

World "Propositions"
Level 2
Title "偽な命題：7は偶数ではない"

Introduction "
`Even (7 : ℤ)` は7が偶数であるという命題です。偽であっても命題です。Leanでその偽性を示すには、否定 `¬ Even (7 : ℤ)` を証明します。
`¬ P` は `P → False` の意味です。整数の偶数性は、ある整数 `k` について `7 = k + k` となることです。仮定からその整数を取り出し、矛盾を導きましょう。
"

/-- 偽な命題：7は偶数ではない。表示された命題を証明してください。 -/
Statement : ¬ Even (7 : ℤ) := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で7が偶数だと仮定します。ゴールは `False` です。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨k, hk⟩` で整数と等式を取り出しましょう。"
  rcases h with ⟨k, hk⟩
  Hint "整数を2回足して7にはなりません。 は整数の線形算術からこの矛盾を示せます。"
  Hint (hidden := true) "整数を2回足して7にはなりません。`omega` は整数の線形算術からこの矛盾を示せます。"
  omega

NewTactic intro rcases omega
NewDefinition Even

Conclusion "
7が偶数だとすると整数 k があり、7 = k + k = 2k です。しかし7は2で割り切れません。矛盾です。
`intro` は否定の仮定を導入し、`rcases` は存在の証人と条件を取り出し、`omega` は整数の線形算術で不可能性を確認しました。証明できないから偽なのではなく、否定を証明したので偽と分かります。
"
