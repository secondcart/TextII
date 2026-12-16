import Game.Topics.OrderRelations

World "OrderRelations"
Level 4
Title "正の自然数の整除：推移性"

Introduction "第10回の整除の推移性と同じ構造です。"

/-- 正の自然数の整除：推移性。表示された命題を証明してください。 -/
Statement : TextII.RelTrans TextII.dvdOrder := by
  Hint "三元と二つの整除条件を導入します。"
  Hint (hidden := true) "入力例：`intro a b c hab hbc`。変数名は画面に合わせてください。"
  intro a b c hab hbc
  Hint "第一の整除条件を展開します。"
  Hint (hidden := true) "入力例：`change a.val ∣ b.val at hab`。変数名は画面に合わせてください。"
  change a.val ∣ b.val at hab
  Hint "第二の整除条件を展開します。"
  Hint (hidden := true) "入力例：`change b.val ∣ c.val at hbc`。変数名は画面に合わせてください。"
  change b.val ∣ c.val at hbc
  Hint "結論も自然数の整除です。"
  Hint (hidden := true) "入力例：`change a.val ∣ c.val`。変数名は画面に合わせてください。"
  change a.val ∣ c.val
  Hint "b の値が a の値の k 倍と分かります。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨k, hk⟩
  Hint "c の値が b の値の l 倍と分かります。"
  Hint (hidden := true) "入力例：`rcases hbc with ⟨l, hl⟩`。変数名は画面に合わせてください。"
  rcases hbc with ⟨l, hl⟩
  Hint "新たな証人を k と l の積にします。"
  Hint (hidden := true) "入力例：`refine ⟨k * l, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨k * l, ?_⟩
  Hint "二つの等式を順に代入します。"
  Hint (hidden := true) "入力例：`rw [hl, hk]`。変数名は画面に合わせてください。"
  rw [hl, hk]
  Hint "積の結合律に相当する等式を示します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem TextII.dvdOrderAnti

Conclusion "証人の積を構成すればよいことを再確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 三元と二つの整除条件を導入します。 Lean：`intro a b c hab hbc`\n2. 定義上等しい具体的な式に読み替える。 第一の整除条件を展開します。 Lean：`change a.val ∣ b.val at hab`\n3. 定義上等しい具体的な式に読み替える。 第二の整除条件を展開します。 Lean：`change b.val ∣ c.val at hbc`\n4. 定義上等しい具体的な式に読み替える。 結論も自然数の整除です。 Lean：`change a.val ∣ c.val`\n5. 仮定を分解し、必要な証人や条件を取り出す。 b の値が a の値の k 倍と分かります。 Lean：`rcases hab with ⟨k, hk⟩`\n6. 仮定を分解し、必要な証人や条件を取り出す。 c の値が b の値の l 倍と分かります。 Lean：`rcases hbc with ⟨l, hl⟩`\n7. 現在のゴールに対応する証明操作を行う。 新たな証人を k と l の積にします。 Lean：`refine ⟨k * l, ?_⟩`\n8. 等式または同値を用いて書き換える。 二つの等式を順に代入します。 Lean：`rw [hl, hk]`\n9. 環の演算規則で多項式の等式を確認する。 積の結合律に相当する等式を示します。 Lean：`ring`"
