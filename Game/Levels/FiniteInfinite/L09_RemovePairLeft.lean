import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 9
Title "対応する元を除く：左逆写像"

Introduction "部分型の等号は元の値の等号に帰着できます。"

/-- 対応する元を除く：左逆写像。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p).symm (TextII.removePair e p x) = x := by
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "元の全単射の左逆写像条件を利用します。"
  Hint (hidden := true) "入力例：`exact e.symm_apply_apply x.val`。変数名は画面に合わせてください。"
  exact e.symm_apply_apply x.val


Conclusion "除いた後も逆写像条件が成立します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n2. 得られた証明を現在の結論に適用する。 元の全単射の左逆写像条件を利用します。 Lean：`exact e.symm_apply_apply x.val`"
