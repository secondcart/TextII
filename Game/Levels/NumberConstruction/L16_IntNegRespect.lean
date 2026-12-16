import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 16
Title "符号の反転も代表元によらない"

Introduction "符号の反転も代表元によらない。定義と既習の定理を一つずつ使いましょう。"

/-- 符号の反転も代表元によらない。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  Hint "交差和の仮定を展開します。"
  Hint (hidden := true) "入力例：`change p.1 + q.2 = p.2 + q.1 at h`。変数名は画面に合わせてください。"
  change p.1 + q.2 = p.2 + q.1 at h
  Hint "符号反転後の交差和です。"
  Hint (hidden := true) "入力例：`change p.2 + q.1 = p.1 + q.2`。変数名は画面に合わせてください。"
  change p.2 + q.1 = p.1 + q.2
  Hint "等号を反転させます。"
  Hint (hidden := true) "入力例：`exact h.symm`。変数名は画面に合わせてください。"
  exact h.symm

NewTheorem TextII.intMulMk

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 交差和の仮定を展開します。 Lean：`change p.1 + q.2 = p.2 + q.1 at h`\n2. 定義上等しい具体的な式に読み替える。 符号反転後の交差和です。 Lean：`change p.2 + q.1 = p.1 + q.2`\n3. 得られた証明を現在の結論に適用する。 等号を反転させます。 Lean：`exact h.symm`"
