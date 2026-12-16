import Game.Topics.Relations

World "Relations"
Level 19
Title "整数の整除関係：推移性"

Introduction "b = a*k, c = b*l なら c = a*(k*l) です。証人の積を選ぶことが重要です。"

/-- 整数の整除関係：推移性。表示された命題を証明してください。 -/
Statement : TextII.RelTrans TextII.dvdRel := by
  Hint "推移性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelTrans`。変数名は画面に合わせてください。"
  unfold TextII.RelTrans
  Hint "三つの整数と二つの整除関係を導入します。"
  Hint (hidden := true) "入力例：`intro a b c hab hbc`。変数名は画面に合わせてください。"
  intro a b c hab hbc
  Hint "b = a*k を満たす k を取り出します。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨k, hk⟩
  Hint "c = b*l を満たす l を取り出します。"
  Hint (hidden := true) "入力例：`rcases hbc with ⟨l, hl⟩`。変数名は画面に合わせてください。"
  rcases hbc with ⟨l, hl⟩
  Hint "結論を存在命題に展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.dvdRel`。変数名は画面に合わせてください。"
  unfold TextII.dvdRel
  Hint "新しい証人 k*l を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨k * l, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨k * l, ?_⟩
  Hint "c を b*l に、b を a*k に書き換えます。"
  Hint (hidden := true) "入力例：`rw [hl, hk]`。変数名は画面に合わせてください。"
  rw [hl, hk]
  Hint "積の結合に対応する等式を証明します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem TextII.dvdRelRefl

Conclusion "整除の推移性では二つの証人を掛け合わせます。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 推移性の定義を展開します。 Lean：`unfold TextII.RelTrans`\n2. 仮定を置くか、任意の対象を固定する。 三つの整数と二つの整除関係を導入します。 Lean：`intro a b c hab hbc`\n3. 仮定を分解し、必要な証人や条件を取り出す。 b = a*k を満たす k を取り出します。 Lean：`rcases hab with ⟨k, hk⟩`\n4. 仮定を分解し、必要な証人や条件を取り出す。 c = b*l を満たす l を取り出します。 Lean：`rcases hbc with ⟨l, hl⟩`\n5. 定義を展開する。 結論を存在命題に展開します。 Lean：`unfold TextII.dvdRel`\n6. 現在のゴールに対応する証明操作を行う。 新しい証人 k*l を選びます。 Lean：`refine ⟨k * l, ?_⟩`\n7. 等式または同値を用いて書き換える。 c を b*l に、b を a*k に書き換えます。 Lean：`rw [hl, hk]`\n8. 環の演算規則で多項式の等式を確認する。 積の結合に対応する等式を証明します。 Lean：`ring`"
