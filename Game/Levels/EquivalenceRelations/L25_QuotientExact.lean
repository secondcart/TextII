import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 25
Title "商型：同値でない代表元は異なる"

Introduction "商型で等しいと仮定し、代表元が合同だと導いて矛盾させます。"

/-- 商型：同値でない代表元は異なる。表示された命題を証明してください。 -/
Statement : TextII.q3 1 ≠ TextII.q3 2 := by
  Hint "二つの商の元が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "q3 を展開します。"
  Hint (hidden := true) "入力例：`change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 2 at h`。変数名は画面に合わせてください。"
  change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 2 at h
  Hint (strict := true) "商の等号から合同関係を導きます。"
  Hint (hidden := true) "入力例：`have hr : TextII.modRel 3 1 2 := Quotient.exact h`。変数名は画面に合わせてください。"
  have hr : TextII.modRel 3 1 2 := Quotient.exact h
  Hint "1-2=3*k を満たす整数を取り出します。"
  Hint (hidden := true) "入力例：`rcases hr with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases hr with ⟨k, hk⟩
  Hint "このような整数は存在しません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem Quotient.exact

Conclusion "Quotient.exact は商型の等号から代表元の同値性を取り出します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの商の元が等しいと仮定します。 Lean：`intro h`\n2. 定義上等しい具体的な式に読み替える。 q3 を展開します。 Lean：`change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 2 at h`\n3. 後で利用する中間結果を証明する。 商の等号から合同関係を導きます。 Lean：`have hr : TextII.modRel 3 1 2 := Quotient.exact h`\n4. 仮定を分解し、必要な証人や条件を取り出す。 1-2=3*k を満たす整数を取り出します。 Lean：`rcases hr with ⟨k, hk⟩`\n5. 整数・自然数の線形算術を確認する。 このような整数は存在しません。 Lean：`omega`"
