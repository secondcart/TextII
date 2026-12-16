import Game.Topics.Relations

World "Relations"
Level 15
Title "自然数の順序：推移性"

Introduction "a ≤ b と b ≤ c なら a ≤ c です。"

/-- 自然数の順序：推移性。表示された命題を証明してください。 -/
Statement : TextII.RelTrans TextII.leRel := by
  Hint "推移性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelTrans`。変数名は画面に合わせてください。"
  unfold TextII.RelTrans
  Hint "三つの対象と二つの関係を導入します。"
  Hint (hidden := true) "入力例：`intro a b c hab hbc`。変数名は画面に合わせてください。"
  intro a b c hab hbc
  Hint "最初の関係を不等式にします。"
  Hint (hidden := true) "入力例：`change a ≤ b at hab`。変数名は画面に合わせてください。"
  change a ≤ b at hab
  Hint "次の関係も不等式にします。"
  Hint (hidden := true) "入力例：`change b ≤ c at hbc`。変数名は画面に合わせてください。"
  change b ≤ c at hbc
  Hint "結論を不等式にします。"
  Hint (hidden := true) "入力例：`change a ≤ c`。変数名は画面に合わせてください。"
  change a ≤ c
  Hint "不等号の推移律でつなぎます。"
  Hint (hidden := true) "入力例：`exact le_trans hab hbc`。変数名は画面に合わせてください。"
  exact le_trans hab hbc

NewTheorem le_trans

Conclusion "自然数の順序は反射的・反対称的・推移的です。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 推移性の定義を展開します。 Lean：`unfold TextII.RelTrans`\n2. 仮定を置くか、任意の対象を固定する。 三つの対象と二つの関係を導入します。 Lean：`intro a b c hab hbc`\n3. 定義上等しい具体的な式に読み替える。 最初の関係を不等式にします。 Lean：`change a ≤ b at hab`\n4. 定義上等しい具体的な式に読み替える。 次の関係も不等式にします。 Lean：`change b ≤ c at hbc`\n5. 定義上等しい具体的な式に読み替える。 結論を不等式にします。 Lean：`change a ≤ c`\n6. 得られた証明を現在の結論に適用する。 不等号の推移律でつなぎます。 Lean：`exact le_trans hab hbc`"
