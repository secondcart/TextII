import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 25
Title "対角線の番号付けは単射"

Introduction "対角線の番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 対角線の番号付けは単射。 -/
Statement : Function.Injective TextII.diagCode := by
  Hint "二つの組の番号が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro p q h`。変数名は画面に合わせてください。"
  intro p q h
  Hint "第一の組を分解します。"
  Hint (hidden := true) "入力例：`rcases p with ⟨a, b⟩`。変数名は画面に合わせてください。"
  rcases p with ⟨a, b⟩
  Hint "第二の組を分解します。"
  Hint (hidden := true) "入力例：`rcases q with ⟨c, d⟩`。変数名は画面に合わせてください。"
  rcases q with ⟨c, d⟩
  Hint (strict := true) "等しい番号は同じ対角線に属します。"
  Hint (hidden := true) "入力例：`have hs := TextII.diagSame a b c d h`。変数名は画面に合わせてください。"
  have hs := TextII.diagSame a b c d h
  Hint "番号の定義を展開します。"
  Hint (hidden := true) "入力例：`change TextII.tri (a + b) + a = TextII.tri (c + d) + c at h`。変数名は画面に合わせてください。"
  change TextII.tri (a + b) + a = TextII.tri (c + d) + c at h
  Hint "三角数の部分を共通にします。"
  Hint (hidden := true) "入力例：`rw [hs] at h`。変数名は画面に合わせてください。"
  rw [hs] at h
  Hint (strict := true) "第一成分が一致します。"
  Hint (hidden := true) "入力例：`have ha : a = c := by omega`。変数名は画面に合わせてください。"
  have ha : a = c := by omega
  Hint (strict := true) "和の一致から第二成分も一致します。"
  Hint (hidden := true) "入力例：`have hb : b = d := by omega`。変数名は画面に合わせてください。"
  have hb : b = d := by omega
  Hint "第一成分を置き換えます。"
  Hint (hidden := true) "入力例：`subst c`。変数名は画面に合わせてください。"
  subst c
  Hint "第二成分を置き換えます。"
  Hint (hidden := true) "入力例：`subst d`。変数名は画面に合わせてください。"
  subst d
  Hint "同じ順序対の等号です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.diagSame

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの組の番号が等しいと仮定します。 Lean：`intro p q h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 第一の組を分解します。 Lean：`rcases p with ⟨a, b⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 第二の組を分解します。 Lean：`rcases q with ⟨c, d⟩`\n4. 後で利用する中間結果を証明する。 等しい番号は同じ対角線に属します。 Lean：`have hs := TextII.diagSame a b c d h`\n5. 定義上等しい具体的な式に読み替える。 番号の定義を展開します。 Lean：`change TextII.tri (a + b) + a = TextII.tri (c + d) + c at h`\n6. 等式または同値を用いて書き換える。 三角数の部分を共通にします。 Lean：`rw [hs] at h`\n7. 後で利用する中間結果を証明する。 第一成分が一致します。 Lean：`have ha : a = c := by omega`\n8. 後で利用する中間結果を証明する。 和の一致から第二成分も一致します。 Lean：`have hb : b = d := by omega`\n9. 等しい対象を置き換える。 第一成分を置き換えます。 Lean：`subst c`\n10. 等しい対象を置き換える。 第二成分を置き換えます。 Lean：`subst d`\n11. 両辺が定義上等しいことを確認する。 同じ順序対の等号です。 Lean：`rfl`"
