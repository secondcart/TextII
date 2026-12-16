import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 50
Title "演習19.8-B：三元集合との直積の全射"

Introduction "演習19.8-B：三元集合との直積の全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 演習19.8-B：三元集合との直積の全射。 -/
Statement : Function.Surjective TextII.block3 := by
  Hint "任意の番号を取ります。"
  Hint (hidden := true) "入力例：`intro m`。変数名は画面に合わせてください。"
  intro m
  Hint (strict := true) "3で割った余りは3未満です。"
  Hint (hidden := true) "入力例：`have hm : m % 3 < 3 := by omega`。変数名は画面に合わせてください。"
  have hm : m % 3 < 3 := by omega
  Hint "商と余りを証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩
  Hint "番号の定義を展開します。"
  Hint (hidden := true) "入力例：`change 3 * (m / 3) + m % 3 = m`。変数名は画面に合わせてください。"
  change 3 * (m / 3) + m % 3 = m
  Hint "除法の商と余りの関係を利用します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.block3Inj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の番号を取ります。 Lean：`intro m`\n2. 後で利用する中間結果を証明する。 3で割った余りは3未満です。 Lean：`have hm : m % 3 < 3 := by omega`\n3. 現在のゴールに対応する証明操作を行う。 商と余りを証人にします。 Lean：`refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩`\n4. 定義上等しい具体的な式に読み替える。 番号の定義を展開します。 Lean：`change 3 * (m / 3) + m % 3 = m`\n5. 整数・自然数の線形算術を確認する。 除法の商と余りの関係を利用します。 Lean：`omega`"
