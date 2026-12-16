import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 65
Title "整数から自作有理数への単射"

Introduction "整数から自作有理数への単射。定義と既習の定理を一つずつ使いましょう。"

/-- 整数から自作有理数への単射。 -/
Statement : Function.Injective TextII.intToMyRat := by
  Hint "像が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro a b h`。変数名は画面に合わせてください。"
  intro a b h
  Hint "代表元の等号を明示します。"
  Hint (hidden := true) "入力例：`change TextII.mkRat (TextII.frac a 1 (by norm_num)) = TextII.mkRat (TextII.frac b 1 (by norm_num)) at h`。変数名は画面に合わせてください。"
  change TextII.mkRat (TextII.frac a 1 (by norm_num)) = TextII.mkRat (TextII.frac b 1 (by norm_num)) at h
  Hint (strict := true) "代表元の同値関係を得ます。"
  Hint (hidden := true) "入力例：`have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h`。変数名は画面に合わせてください。"
  have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h
  Hint "交差積を展開します。"
  Hint (hidden := true) "入力例：`change a * 1 = 1 * b at hr`。変数名は画面に合わせてください。"
  change a * 1 = 1 * b at hr
  Hint "1との積を簡約します。"
  Hint (hidden := true) "入力例：`simp only [mul_one, one_mul] at hr`。変数名は画面に合わせてください。"
  simp only [mul_one, one_mul] at hr
  Hint "得られた等号を使います。"
  Hint (hidden := true) "入力例：`exact hr`。変数名は画面に合わせてください。"
  exact hr

NewDefinition TextII.intToMyRat
NewTheorem TextII.natToMyIntInj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 像が等しいと仮定します。 Lean：`intro a b h`\n2. 定義上等しい具体的な式に読み替える。 代表元の等号を明示します。 Lean：`change TextII.mkRat (TextII.frac a 1 (by norm_num)) = TextII.mkRat (TextII.frac b 1 (by norm_num)) at h`\n3. 後で利用する中間結果を証明する。 代表元の同値関係を得ます。 Lean：`have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h`\n4. 定義上等しい具体的な式に読み替える。 交差積を展開します。 Lean：`change a * 1 = 1 * b at hr`\n5. 指定された規則で式を簡約する。 1との積を簡約します。 Lean：`simp only [mul_one, one_mul] at hr`\n6. 得られた証明を現在の結論に適用する。 得られた等号を使います。 Lean：`exact hr`"
