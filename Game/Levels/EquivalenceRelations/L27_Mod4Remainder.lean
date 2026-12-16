import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 27
Title "演習11.8-B準備：整数は剰余と合同"

Introduction "正の除数4に対する整数の剰余は0以上4未満です。商 n/4 と剰余 n%4 の関係を使います。"

/-- 演習11.8-B準備：整数は剰余と合同。表示された命題を証明してください。 -/
Statement (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  Hint "商 n/4 を合同関係の証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨n / 4, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨n / 4, ?_⟩
  Hint "商と剰余の関係 n=4*(n/4)+n%4 を整数算術で利用します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


NewTheorem TextII.class4Description

Conclusion "負の整数でも同じ証明が成立します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 商 n/4 を合同関係の証人にします。 Lean：`refine ⟨n / 4, ?_⟩`\n2. 整数・自然数の線形算術を確認する。 商と剰余の関係 n=4*(n/4)+n%4 を整数算術で利用します。 Lean：`omega`"
