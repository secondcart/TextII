import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 27
Title "演習11.8-B準備：整数は剰余と合同"

Introduction "正の除数4に対する整数の剰余は0以上4未満です。商 n/4 と剰余 n%4 の関係を使います。"

/-- 演習11.8-B準備：整数は剰余と合同。表示された命題を証明してください。 -/
Statement (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  Hint "商 n/4 を合同関係の証人にします。"
  refine ⟨n / 4, ?_⟩
  Hint "商と剰余の関係 n=4*(n/4)+n%4 を整数算術で利用します。"
  omega


NewTheorem TextII.class4Description

Conclusion "負の整数でも同じ証明が成立します。"
