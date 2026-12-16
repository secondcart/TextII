import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 35
Title "同じ濃度でも順序同型とは限らない"

Introduction "
正の自然数と整数は同じ濃度でした。それを証明した全単射に、順序を保つという条件も加えられるかを調べます。
"

/-- 同じ濃度でも順序同型とは限らない。 -/
Statement : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  Hint (strict := true) "濃度の一致と順序同型の不存在を別々に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "第18回で正の自然数と整数の濃度が等しいと証明しました。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.exercise18_5`"
  exact TextII.exercise18_5
  Hint (strict := true) "今回証明した不存在を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.noOrderBijection`"
  exact TextII.noOrderBijection

NewTheorem TextII.noOrderBijection TextII.exercise18_5

Conclusion "
### 紙の証明
正の自然数と整数の間には全単射がある。しかし最小元を持つ集合からの順序を保つ全射は、最小元を行き先の最小元に送る。整数には最小元がないので順序を保つ全単射は取れない。
"
