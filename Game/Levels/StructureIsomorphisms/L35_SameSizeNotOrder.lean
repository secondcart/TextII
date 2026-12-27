import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 35
Title "同じ濃度でも順序同型とは限らない"

Introduction "
第18回第53問では正の自然数と整数の濃度を比べました。第34問の結論と両立するのはなぜでしょうか。
"

/-- 同じ濃度でも順序同型とは限らない。 -/
Statement : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  Hint "全単射の存在と、順序を保つ全単射の不存在に分けましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "順序を問わない場合の対応には、第18回第53問の定理を使います。"
  Hint (hidden := true) "入力例　`exact TextII.posNatSameSizeInt`"
  exact TextII.posNatSameSizeInt
  Hint "順序を保つという条件を加えた場合は、第34問の結論を使えます。"
  Hint (hidden := true) "入力例　`exact TextII.noOrderBijection`"
  exact TextII.noOrderBijection

NewTheorem TextII.noOrderBijection TextII.posNatSameSizeInt

Conclusion "
### 紙の証明
第18回第53問により、正の自然数全体と整数全体の間には全単射があります。しかし前者にある最小元が後者にはないので、第34問のとおり順序を保つ全単射はありません。濃度の一致だけから順序同型は導けません。

### 紙で考える課題
第19回を振り返り、整数全体と有理数全体の濃度を比べましょう。次に「すぐ次の元がある」という性質を使って、通常の順序では順序同型にならないことを説明してください。
"
