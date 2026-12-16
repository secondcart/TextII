import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 27
Title "整数は剰余と合同"

Introduction "
整数 n に対する余り `n % 4` を代表元にできる理由を示します。差が 4 の何倍になるか、商と余りの等式から読み取ってください。
"

/-- 整数は剰余と合同。 -/
Statement (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  Hint (strict := true) "商 {n}/4 を合同関係の証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{n} / 4, ?_⟩`"
  refine ⟨n / 4, ?_⟩
  Hint (strict := true) "商と剰余の関係 {n}=4*({n}/4)+{n}%4 を整数算術で利用します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.class4Description

Conclusion "
### 紙の証明
整数の除法により n = 4×(n / 4) + n % 4 です。余りを左に移すと、n と余りの差は商の 4 倍です。よって二つの整数は法 4 で合同です。
"
