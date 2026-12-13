import Game.Topics.Relations

World "Relations"
Level 15
Title "自然数の順序：推移性"

Introduction "a ≤ b と b ≤ c なら a ≤ c です。"

/-- 自然数の順序：推移性。表示された命題を証明してください。 -/
Statement : TextII.RelTrans TextII.leRel := by
  Hint "推移性の定義を展開します。"
  unfold TextII.RelTrans
  Hint "三つの対象と二つの関係を導入します。"
  intro a b c hab hbc
  Hint "最初の関係を不等式にします。"
  change a ≤ b at hab
  Hint "次の関係も不等式にします。"
  change b ≤ c at hbc
  Hint "結論を不等式にします。"
  change a ≤ c
  Hint "不等号の推移律でつなぎます。"
  exact le_trans hab hbc

NewTheorem le_trans

Conclusion "自然数の順序は反射的・反対称的・推移的です。"
