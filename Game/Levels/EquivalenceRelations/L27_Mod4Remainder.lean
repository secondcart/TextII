import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 27
Title "整数は剰余と合同"

Introduction "
整数 n を 4 で割った余り `n % 4` が、n と同じ類を表すことを示します。商と余りの等式のどこに、4 の倍数が現れますか。
"

/-- 整数は剰余と合同。 -/
Statement (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  Hint "{n} から余りを引いた差は 4 の何倍ですか。整数の除法で、倍率に当たる量を考えましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{n} / 4, ?_⟩`"
  refine ⟨n / 4, ?_⟩
  Hint "整数の除法で商と余りが満たす等式を使って確認します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.class4Description

Conclusion "
### 紙の証明
整数の除法により n = 4×(n / 4) + n % 4 です。余りを左に移すと、n と余りの差は商の 4 倍です。よって二つの整数は法 4 で合同です。
"
