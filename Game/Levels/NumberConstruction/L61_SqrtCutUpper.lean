import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 61
Title "有理数の切断：上界の条件"

Introduction "有理数の切断：上界の条件。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：上界の条件。 -/
Statement (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  Hint "任意の切断の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change x ≤ 0 ∨ x ^ 2 < 2 at hx`。変数名は画面に合わせてください。"
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  Hint "二つの場合を分けます。"
  Hint (hidden := true) "入力例：`rcases hx with h | h`。変数名は画面に合わせてください。"
  rcases hx with h | h
  Hint "非正なら直ちに上界以下です。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "平方が2未満の場合、上界を超えると仮定します。"
  Hint (hidden := true) "入力例：`by_contra hn`。変数名は画面に合わせてください。"
  by_contra hn
  Hint (strict := true) "上界を超えるので正です。"
  Hint (hidden := true) "入力例：`have hlt : s < x := lt_of_not_ge hn`。変数名は画面に合わせてください。"
  have hlt : s < x := lt_of_not_ge hn
  Hint "平方を比較すると矛盾です。"
  Hint (hidden := true) "入力例：`nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]`。変数名は画面に合わせてください。"
  nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]

NewTheorem TextII.sqrtCutIsCut

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の切断の元を取ります。 Lean：`intro x hx`\n2. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change x ≤ 0 ∨ x ^ 2 < 2 at hx`\n3. 仮定を分解し、必要な証人や条件を取り出す。 二つの場合を分けます。 Lean：`rcases hx with h | h`\n4. 線形の等式・不等式から結論を導く。 非正なら直ちに上界以下です。 Lean：`linarith`\n5. 結論の否定を仮定して矛盾を導く。 平方が2未満の場合、上界を超えると仮定します。 Lean：`by_contra hn`\n6. 後で利用する中間結果を証明する。 上界を超えるので正です。 Lean：`have hlt : s < x := lt_of_not_ge hn`\n7. 多項式の等式・不等式から結論を導く。 平方を比較すると矛盾です。 Lean：`nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]`"
